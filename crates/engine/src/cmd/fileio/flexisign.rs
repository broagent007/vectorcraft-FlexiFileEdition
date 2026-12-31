//! Native pure-Rust importer for FlexiSIGN (`.fs`) documents.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::io::Read as _;

use craft_cfb::{CompoundFile, Limits};
use flate2::read::ZlibDecoder;
use image::{ColorType, ImageEncoder};
use vectorcraft_format::base64_encode;

use super::load::err;
use super::reader::{Read, Reading, Source};
use super::svg;

const PTS_PER_INCH: f64 = 72.0;
const MAX_STREAM_BYTES: u64 = 128 << 20;

#[derive(Clone, Copy)]
struct Node {
    anchor: (f64, f64),
    handle_in: (f64, f64),
    handle_out: (f64, f64),
}

struct Subpath {
    nodes: Vec<Node>,
    fill_rgb: (f64, f64, f64),
    has_fill: bool,
    stroke_rgb: Option<(f64, f64, f64)>,
    stroke_width: f64,
}

struct Raster {
    min_x: f64,
    min_y: f64,
    max_x: f64,
    max_y: f64,
    mime: &'static str,
    b64: String,
}

fn find_bytes(haystack: &[u8], needle: &[u8], mut start: usize) -> Option<usize> {
    if needle.is_empty() || start + needle.len() > haystack.len() {
        return None;
    }
    while start + needle.len() <= haystack.len() {
        if &haystack[start..start + needle.len()] == needle {
            return Some(start);
        }
        start += 1;
    }
    None
}

fn rfind_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || needle.len() > haystack.len() {
        return None;
    }
    let mut i = haystack.len() - needle.len();
    loop {
        if &haystack[i..i + needle.len()] == needle {
            return Some(i);
        }
        if i == 0 {
            return None;
        }
        i -= 1;
    }
}

fn read_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(b[off..off + 4].try_into().unwrap_or([0; 4]))
}

fn read_f64(b: &[u8], off: usize) -> f64 {
    f64::from_le_bytes(b[off..off + 8].try_into().unwrap_or([0; 8]))
}

fn decompress_stream(raw: &[u8]) -> Option<Vec<u8>> {
    let idx = find_bytes(raw, b"\x78\x9c", 0).or_else(|| find_bytes(raw, b"\x78\xda", 0))?;
    let mut dec = ZlibDecoder::new(&raw[idx..]);
    let mut out = Vec::new();
    dec.read_to_end(&mut out).ok()?;
    Some(out)
}

fn split_ref_records(raw: &[u8]) -> Vec<(u32, &[u8])> {
    if raw.len() < 30 {
        return Vec::new();
    }
    let mut starts = vec![26usize];
    let mut pos = 26usize;
    while let Some(idx) = find_bytes(raw, b"\x0d\x90", pos) {
        if idx + 6 > raw.len() {
            break;
        }
        starts.push(idx);
        pos = idx + 6;
    }
    let mut recs = Vec::with_capacity(starts.len());
    for (i, &st) in starts.iter().enumerate() {
        let end = starts.get(i + 1).copied().unwrap_or(raw.len());
        let id = if st == 26 { 1 } else { read_u32(raw, st + 2) };
        recs.push((id, &raw[st..end]));
    }
    recs
}

fn parse_palette(data: &[u8]) -> HashMap<u32, (f64, f64, f64)> {
    let mut pal = HashMap::new();
    pal.insert(1, (0.0, 0.0, 0.0));
    for (cid, chunk) in split_ref_records(data) {
        let mut rgb = (0.0, 0.0, 0.0);
        if let Some(t) = find_bytes(chunk, b"\x0b\x08\x00\x00\x00", 0) {
            if t + 8 <= chunk.len() {
                rgb = (f64::from(chunk[t + 5]) / 255.0, f64::from(chunk[t + 6]) / 255.0, f64::from(chunk[t + 7]) / 255.0);
            }
        } else if let Some(t) = find_bytes(chunk, b"\x02\x25\x00\x00\x00\x00", 0) {
            if t + 38 <= chunk.len() {
                let (c, m, y, k) = (read_f64(chunk, t + 6), read_f64(chunk, t + 14), read_f64(chunk, t + 22), read_f64(chunk, t + 30));
                if [c, m, y, k].iter().all(|v| (0.0..=255.0).contains(v)) {
                    rgb = ((1.0 - c / 255.0) * (1.0 - k / 255.0), (1.0 - m / 255.0) * (1.0 - k / 255.0), (1.0 - y / 255.0) * (1.0 - k / 255.0));
                }
            }
        }
        pal.insert(cid, rgb);
    }
    pal
}

fn parse_brushes(data: &[u8]) -> HashMap<u32, u32> {
    let mut map = HashMap::new();
    for (start_id, chunk) in split_ref_records(data) {
        let bid = if start_id == 1 && chunk.len() >= 4 { read_u32(chunk, 0) } else { start_id };
        let mut pos = 0;
        let mut last_cid = None;
        while let Some(idx) = find_bytes(chunk, b"\x01\x09\x00\x00\x00", pos) {
            pos = idx + 5;
            if idx + 9 <= chunk.len() {
                last_cid = Some(read_u32(chunk, idx + 5));
            }
        }
        if let Some(cid) = last_cid {
            map.insert(bid, cid);
        }
    }
    map
}

fn parse_pens(data: &[u8]) -> HashMap<u32, (u32, f64)> {
    let mut map = HashMap::new();
    for (start_id, chunk) in split_ref_records(data) {
        let pid = if start_id == 1 && chunk.len() >= 4 { read_u32(chunk, 0) } else { start_id };
        let cid = find_bytes(chunk, b"\x01\x09\x00\x00\x00", 0).filter(|&o| o + 9 <= chunk.len()).map(|o| read_u32(chunk, o + 5)).unwrap_or(1);
        let w_pt = find_bytes(chunk, b"\x02\x0d\x00\x00\x00", 0)
            .filter(|&o| o + 13 <= chunk.len())
            .map(|o| read_f64(chunk, o + 5))
            .filter(|v| v.is_finite() && (0.0..=100.0).contains(v))
            .map(|v| v * PTS_PER_INCH)
            .unwrap_or(0.0);
        map.insert(pid, (cid, w_pt));
    }
    map
}

fn resolve_paint(
    hdr: &[u8],
    palette: &HashMap<u32, (f64, f64, f64)>,
    brushes: &HashMap<u32, u32>,
    pens: &HashMap<u32, (u32, f64)>,
) -> (Option<(f64, f64, f64)>, Option<(f64, f64, f64)>, f64) {
    let mut fill = Some((0.0, 0.0, 0.0));
    let mut stroke = None;
    let mut stroke_w = 0.0;
    let mut refs = Vec::new();
    let mut p = 0;
    while let Some(idx) = find_bytes(hdr, b"\x01\x09\x00\x00\x00", p) {
        p = idx + 5;
        if idx + 14 <= hdr.len() && &hdr[idx + 9..idx + 14] == b"\x02\x09\x00\x00\x00" {
            refs.push(read_u32(hdr, idx + 5));
        }
    }
    if let Some(&bid) = refs.first() {
        if bid == 0 {
            fill = None;
        } else {
            let cid = brushes.get(&bid).copied().unwrap_or(bid);
            if let Some(&rgb) = palette.get(&cid) {
                fill = Some(rgb);
            }
        }
        if let Some(&pid) = refs.get(1) {
            if let Some(&(cid, w)) = pens.get(&pid) {
                if w > 0.0 {
                    stroke = Some(palette.get(&cid).copied().unwrap_or((0.0, 0.0, 0.0)));
                    stroke_w = w;
                }
            }
        }
    }
    (fill, stroke, stroke_w)
}

fn decode_all(
    data: &[u8],
    palette: &HashMap<u32, (f64, f64, f64)>,
    brushes: &HashMap<u32, u32>,
    pens: &HashMap<u32, (u32, f64)>,
) -> Vec<(usize, Subpath)> {
    let mut out = Vec::new();

    // 1. Standard Bezier subpaths (0x0d 0x90 + u32 node_count + N * 49-byte nodes)
    let mut pos = 0;
    while let Some(idx) = find_bytes(data, b"\x0d\x90", pos) {
        if idx + 6 > data.len() {
            break;
        }
        if data.get(idx..idx + 7) == Some(b"\x0d\x90\x01\x0d\x00\x00\x00") || data.get(idx..idx + 7) == Some(b"\x0d\x90\x01\x69\x00\x00\x00") {
            pos = idx + 7;
            continue;
        }
        let ncount = read_u32(data, idx + 2) as usize;
        let end_off = idx + 6 + ncount.saturating_mul(49);
        if !(2..=10000).contains(&ncount) || end_off > data.len() {
            pos = idx + 2;
            continue;
        }
        let mut nodes = Vec::with_capacity(ncount);
        let mut ok = true;
        for i in 0..ncount {
            let off = idx + 6 + i * 49;
            let (ax, ay) = (read_f64(data, off + 1), read_f64(data, off + 9));
            let (ix, iy) = (read_f64(data, off + 17), read_f64(data, off + 25));
            let (ox, oy) = (read_f64(data, off + 33), read_f64(data, off + 41));
            if ![ax, ay, ix, iy, ox, oy].iter().all(|v| v.is_finite() && (-1e4..=1e4).contains(v)) {
                ok = false;
                break;
            }
            nodes.push(Node {
                anchor: (ax * PTS_PER_INCH, ay * PTS_PER_INCH),
                handle_in: ((ax + ix) * PTS_PER_INCH, (ay + iy) * PTS_PER_INCH),
                handle_out: ((ax + ox) * PTS_PER_INCH, (ay + oy) * PTS_PER_INCH),
            });
        }
        if ok && !nodes.is_empty() {
            let hdr = &data[idx.saturating_sub(75)..idx];
            let (fill, stroke_rgb, stroke_width) = resolve_paint(hdr, palette, brushes, pens);
            out.push((idx, Subpath { nodes, fill_rgb: fill.unwrap_or((0.0, 0.0, 0.0)), has_fill: fill.is_some(), stroke_rgb, stroke_width }));
            pos = end_off;
        } else {
            pos = idx + 2;
        }
    }

    // 2. Mixed-segment subpaths (0x0d 0x90 0x01 0x0d 0x00 0x00 0x00)
    pos = 0;
    while let Some(idx) = find_bytes(data, b"\x0d\x90\x01\x0d\x00\x00\x00", pos) {
        if idx + 20 > data.len() {
            break;
        }
        let ncount = read_u32(data, idx + 7) as usize;
        let ecount = read_u32(data, idx + 11) as usize;
        let marker = data[idx + 15];
        let blen = read_u32(data, idx + 16) as usize;
        let end_off = idx + 20 + blen;
        if !(2..=5000).contains(&ncount) || ecount == 0 || marker != 0x02 || end_off > data.len() || blen < 16 {
            pos = idx + 7;
            continue;
        }
        let mut p = idx + 20;
        let x0 = read_f64(data, p) * PTS_PER_INCH;
        let y0 = read_f64(data, p + 8) * PTS_PER_INCH;
        p += 16;
        let mut nodes = vec![Node { anchor: (x0, y0), handle_in: (x0, y0), handle_out: (x0, y0) }];
        let mut ok = x0.is_finite() && y0.is_finite();
        for _ in 0..ecount {
            if !ok || p + 4 > end_off {
                ok = false;
                break;
            }
            let st = read_u32(data, p);
            if st == 2 && p + 20 <= end_off {
                let x = read_f64(data, p + 4) * PTS_PER_INCH;
                let y = read_f64(data, p + 12) * PTS_PER_INCH;
                nodes.push(Node { anchor: (x, y), handle_in: (x, y), handle_out: (x, y) });
                p += 20;
            } else if st == 4 && p + 52 <= end_off {
                let x = read_f64(data, p + 4) * PTS_PER_INCH;
                let y = read_f64(data, p + 12) * PTS_PER_INCH;
                let cx1 = read_f64(data, p + 20) * PTS_PER_INCH;
                let cy1 = read_f64(data, p + 28) * PTS_PER_INCH;
                let cx2 = read_f64(data, p + 36) * PTS_PER_INCH;
                let cy2 = read_f64(data, p + 44) * PTS_PER_INCH;
                if let Some(last) = nodes.last_mut() {
                    last.handle_out = (cx1, cy1);
                }
                nodes.push(Node { anchor: (x, y), handle_in: (cx2, cy2), handle_out: (x, y) });
                p += 52;
            } else {
                ok = false;
                break;
            }
        }
        if ok && nodes.len() >= 2 {
            let hdr = &data[idx.saturating_sub(140)..idx];
            let (fill, stroke_rgb, stroke_width) = resolve_paint(hdr, palette, brushes, pens);
            out.push((idx, Subpath { nodes, fill_rgb: fill.unwrap_or((0.0, 0.0, 0.0)), has_fill: fill.is_some(), stroke_rgb, stroke_width }));
        }
        pos = end_off;
    }

    // 3. Native ARectangle (0x0d 0x90 0x01 0x69 0x00 0x00 0x00)
    pos = 0;
    while let Some(idx) = find_bytes(data, b"\x0d\x90\x01\x69\x00\x00\x00", pos) {
        pos = idx + 7;
        if idx + 72 > data.len() || &data[idx + 50..idx + 55] != b"\x01\x15\x00\x00\x00" {
            continue;
        }
        let (w, h) = (read_f64(data, idx + 55), read_f64(data, idx + 63));
        let hdr = &data[idx.saturating_sub(160)..idx];
        if let Some(m_idx) = rfind_bytes(hdr, b"\x01\x35\x00\x00\x00") {
            if m_idx + 53 <= hdr.len() && w > 0.0 && w < 1e4 && h > 0.0 && h < 1e4 {
                let (m11, m12) = (read_f64(hdr, m_idx + 5), read_f64(hdr, m_idx + 13));
                let (m21, m22) = (read_f64(hdr, m_idx + 21), read_f64(hdr, m_idx + 29));
                let (tx, ty) = (read_f64(hdr, m_idx + 37), read_f64(hdr, m_idx + 45));
                let nodes = [(0.0, 0.0), (w, 0.0), (w, h), (0.0, h)]
                    .into_iter()
                    .map(|(lx, ly)| {
                        let pt = ((m11 * lx + m21 * ly + tx) * PTS_PER_INCH, (m12 * lx + m22 * ly + ty) * PTS_PER_INCH);
                        Node { anchor: pt, handle_in: pt, handle_out: pt }
                    })
                    .collect();
                let (fill, stroke_rgb, stroke_width) = resolve_paint(hdr, palette, brushes, pens);
                out.push((idx, Subpath { nodes, fill_rgb: fill.unwrap_or((0.0, 0.0, 0.0)), has_fill: fill.is_some(), stroke_rgb, stroke_width }));
            }
        }
    }

    out.sort_by_key(|(off, _)| *off);
    out
}

fn extract_rasters(cf: &CompoundFile<'_>, page: &[u8]) -> Vec<Raster> {
    let mut rasters = Vec::new();
    if cf.has_stream("/OLE Contents") {
        if let Ok(oc) = cf.read_path_capped("/OLE Contents", MAX_STREAM_BYTES) {
            if oc.len() > 30 && &oc[26..30] == b"\xd0\xcf\x11\xe0" {
                if let Some(p_idx) = find_bytes(page, b"Picture", 0) {
                    let sl = &page[p_idx..(p_idx + 200).min(page.len())];
                    if let Some(b_idx) = find_bytes(sl, b"\x01\x25\x00\x00\x00", 0) {
                        if b_idx + 37 <= sl.len() {
                            let (x0, y0, x1, y1) =
                                (read_f64(sl, b_idx + 5), read_f64(sl, b_idx + 13), read_f64(sl, b_idx + 21), read_f64(sl, b_idx + 29));
                            if let Ok(sub) = CompoundFile::open_with(&oc[26..], Limits::default()) {
                                if sub.has_stream("/CONTENTS") {
                                    if let Ok(sd) = sub.read_path_capped("/CONTENTS", MAX_STREAM_BYTES) {
                                        if let Some(bm) = find_bytes(&sd, b"BM", 0) {
                                            if let Ok(dyn_im) = image::load_from_memory(&sd[bm..]) {
                                                let rgb = dyn_im.to_rgb8();
                                                let mut png = Vec::new();
                                                if image::codecs::png::PngEncoder::new(&mut png)
                                                    .write_image(&rgb, rgb.width(), rgb.height(), ColorType::Rgb8.into())
                                                    .is_ok()
                                                {
                                                    rasters.push(Raster {
                                                        min_x: x0.min(x1) * PTS_PER_INCH,
                                                        min_y: y0.min(y1) * PTS_PER_INCH,
                                                        max_x: x0.max(x1) * PTS_PER_INCH,
                                                        max_y: y0.max(y1) * PTS_PER_INCH,
                                                        mime: "image/png",
                                                        b64: base64_encode(&png),
                                                    });
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let mut pos = 0;
    while let Some(idx) = find_bytes(page, b"Bitmap", pos) {
        pos = idx + 6;
        let sl = &page[idx..(idx + 260).min(page.len())];
        let (Some(m_idx), Some(w_idx), Some(h_idx), Some(d_idx)) = (
            find_bytes(sl, b"\x01\x35\x00\x00\x00", 0),
            find_bytes(sl, b"\x04\x09\x00\x00\x00", 0),
            find_bytes(sl, b"\x05\x09\x00\x00\x00", 0),
            find_bytes(sl, b"\x0c\x09\x00\x00\x00\x00\x00\x00\x00\x0d", 0),
        ) else {
            continue;
        };
        if m_idx + 53 > sl.len() || w_idx + 9 > sl.len() || h_idx + 9 > sl.len() || d_idx + 14 > sl.len() {
            continue;
        }
        let (m11, m12, m21, m22, tx, ty) = (
            read_f64(sl, m_idx + 5),
            read_f64(sl, m_idx + 13),
            read_f64(sl, m_idx + 21),
            read_f64(sl, m_idx + 29),
            read_f64(sl, m_idx + 37),
            read_f64(sl, m_idx + 45),
        );
        let dpi_x = find_bytes(sl, b"\x02\x0d\x00\x00\x00", 0)
            .filter(|&o| o + 13 <= sl.len())
            .map(|o| read_f64(sl, o + 5))
            .filter(|&v| v > 0.0)
            .unwrap_or(72.0);
        let dpi_y = find_bytes(sl, b"\x03\x0d\x00\x00\x00", 0)
            .filter(|&o| o + 13 <= sl.len())
            .map(|o| read_f64(sl, o + 5))
            .filter(|&v| v > 0.0)
            .unwrap_or(72.0);
        let (w, h, blen) = (read_u32(sl, w_idx + 5), read_u32(sl, h_idx + 5), read_u32(sl, d_idx + 10) as usize);
        let pix_start = idx + d_idx + 14;
        let rgb_len = (w as usize).saturating_mul(h as usize).saturating_mul(3);
        if w > 0 && w <= 10000 && h > 0 && h <= 10000 && pix_start + rgb_len <= page.len() && blen >= rgb_len {
            let mut png = Vec::new();
            if image::codecs::png::PngEncoder::new(&mut png).write_image(&page[pix_start..pix_start + rgb_len], w, h, ColorType::Rgb8.into()).is_ok()
            {
                let (wi, hi) = (f64::from(w) / dpi_x, f64::from(h) / dpi_y);
                let cs = [(0.0, 0.0), (wi, 0.0), (wi, hi), (0.0, hi)];
                let gxs: Vec<f64> = cs.iter().map(|(x, y)| (m11 * x + m21 * y + tx) * PTS_PER_INCH).collect();
                let gys: Vec<f64> = cs.iter().map(|(x, y)| (m12 * x + m22 * y + ty) * PTS_PER_INCH).collect();
                rasters.push(Raster {
                    min_x: gxs.iter().copied().fold(f64::INFINITY, f64::min),
                    min_y: gys.iter().copied().fold(f64::INFINITY, f64::min),
                    max_x: gxs.iter().copied().fold(f64::NEG_INFINITY, f64::max),
                    max_y: gys.iter().copied().fold(f64::NEG_INFINITY, f64::max),
                    mime: "image/png",
                    b64: base64_encode(&png),
                });
            }
        }
    }
    rasters
}

fn active_segs(nodes: &[Node]) -> usize {
    let n = nodes.len();
    if n > 2 && (nodes[n - 1].anchor.0 - nodes[0].anchor.0).abs() < 1e-3 && (nodes[n - 1].anchor.1 - nodes[0].anchor.1).abs() < 1e-3 {
        n - 1
    } else {
        n
    }
}

fn flatten(nodes: &[Node], steps: usize) -> Vec<(f64, f64)> {
    let mut pts = Vec::new();
    let segs = active_segs(nodes);
    for i in 0..segs {
        let (p0, c1) = (nodes[i].anchor, nodes[i].handle_out);
        let nxt = &nodes[(i + 1) % nodes.len()];
        let (c2, p3) = (nxt.handle_in, nxt.anchor);
        for s in 0..steps {
            let t = s as f64 / steps as f64;
            let mt = 1.0 - t;
            pts.push((
                mt.powi(3) * p0.0 + 3.0 * mt.powi(2) * t * c1.0 + 3.0 * mt * t.powi(2) * c2.0 + t.powi(3) * p3.0,
                mt.powi(3) * p0.1 + 3.0 * mt.powi(2) * t * c1.1 + 3.0 * mt * t.powi(2) * c2.1 + t.powi(3) * p3.1,
            ));
        }
    }
    pts
}

fn pip(px: f64, py: f64, poly: &[(f64, f64)]) -> bool {
    let mut inside = false;
    for i in 0..poly.len() {
        let ((x1, y1), (x2, y2)) = (poly[i], poly[(i + 1) % poly.len()]);
        if ((y1 > py) != (y2 > py)) && (px < (x2 - x1) * (py - y1) / (if (y2 - y1).abs() > 1e-12 { y2 - y1 } else { 1e-12 }) + x1) {
            inside = !inside;
        }
    }
    inside
}

fn hex_color(rgb: (f64, f64, f64)) -> String {
    format!(
        "#{:02x}{:02x}{:02x}",
        (rgb.0.clamp(0.0, 1.0) * 255.0).round() as u8,
        (rgb.1.clamp(0.0, 1.0) * 255.0).round() as u8,
        (rgb.2.clamp(0.0, 1.0) * 255.0).round() as u8
    )
}

pub(super) fn read(source: Source<'_>, reading: &Reading<'_>) -> crate::Result<Read> {
    let whole = source.whole().map_err(|e| err(format!("can't read FlexiSIGN file: {e}")))?;
    let cf = CompoundFile::open_with(whole.head(), Limits::default()).map_err(|e| err(format!("invalid FlexiSIGN OLE file: {e}")))?;
    let pal = cf.read_path_capped("/FlexiSIGN Contents/Reference/AColorItem Data", MAX_STREAM_BYTES).map(|b| parse_palette(&b)).unwrap_or_default();
    let brushes =
        cf.read_path_capped("/FlexiSIGN Contents/Reference/ASolidBrushItem Data", MAX_STREAM_BYTES).map(|b| parse_brushes(&b)).unwrap_or_default();
    let pens = cf.read_path_capped("/FlexiSIGN Contents/Reference/APenItem Data", MAX_STREAM_BYTES).map(|b| parse_pens(&b)).unwrap_or_default();
    let raw_obj =
        cf.read_path_capped("/FlexiSIGN Contents/Page 1/Objects", MAX_STREAM_BYTES).map_err(|e| err(format!("missing FlexiSIGN objects: {e}")))?;
    let page = decompress_stream(&raw_obj).ok_or_else(|| err("failed to decompress FlexiSIGN Page 1/Objects"))?;

    let mut subpaths: Vec<Subpath> = decode_all(&page, &pal, &brushes, &pens).into_iter().map(|(_, s)| s).collect();
    let mut rasters = extract_rasters(&cf, &page);
    if subpaths.is_empty() && rasters.is_empty() {
        return Err(err("no vector paths or images found in FlexiSIGN file"));
    }

    let (mut min_x, mut min_y, mut max_x, mut max_y) = (f64::INFINITY, f64::INFINITY, f64::NEG_INFINITY, f64::NEG_INFINITY);
    for sp in &subpaths {
        for nd in &sp.nodes {
            for (x, y) in [nd.anchor, nd.handle_in, nd.handle_out] {
                min_x = min_x.min(x);
                min_y = min_y.min(y);
                max_x = max_x.max(x);
                max_y = max_y.max(y);
            }
        }
    }
    for r in &rasters {
        min_x = min_x.min(r.min_x);
        min_y = min_y.min(r.min_y);
        max_x = max_x.max(r.max_x);
        max_y = max_y.max(r.max_y);
    }
    let (w, h) = ((max_x - min_x).max(1.0), (max_y - min_y).max(1.0));
    for sp in &mut subpaths {
        for nd in &mut sp.nodes {
            nd.anchor = (nd.anchor.0 - min_x, max_y - nd.anchor.1);
            nd.handle_in = (nd.handle_in.0 - min_x, max_y - nd.handle_in.1);
            nd.handle_out = (nd.handle_out.0 - min_x, max_y - nd.handle_out.1);
        }
    }
    for r in &mut rasters {
        let (ny0, ny1) = (max_y - r.max_y, max_y - r.min_y);
        r.min_x -= min_x;
        r.max_x -= min_x;
        r.min_y = ny0;
        r.max_y = ny1;
    }

    let mut polys: Vec<(usize, Vec<(f64, f64)>, f64, f64, f64)> = Vec::new();
    for (i, sp) in subpaths.iter().enumerate() {
        if sp.nodes.len() >= 3 {
            let p = flatten(&sp.nodes, 10);
            if !p.is_empty() {
                let (x0, x1) = (p.iter().map(|q| q.0).fold(f64::INFINITY, f64::min), p.iter().map(|q| q.0).fold(f64::NEG_INFINITY, f64::max));
                let (y0, y1) = (p.iter().map(|q| q.1).fold(f64::INFINITY, f64::min), p.iter().map(|q| q.1).fold(f64::NEG_INFINITY, f64::max));
                polys.push((
                    i,
                    p.clone(),
                    (x1 - x0) * (y1 - y0),
                    p.iter().map(|q| q.0).sum::<f64>() / p.len() as f64,
                    p.iter().map(|q| q.1).sum::<f64>() / p.len() as f64,
                ));
            }
        }
    }
    polys.sort_by(|a, b| b.2.partial_cmp(&a.2).unwrap_or(std::cmp::Ordering::Equal));
    let mut is_hole = vec![false; subpaths.len()];
    let mut holes_of = vec![Vec::<usize>::new(); subpaths.len()];
    for j in 0..polys.len() {
        let (in_idx, _, in_area, cx, cy) = &polys[j];
        for k in (0..j).rev() {
            let (out_idx, out_poly, out_area, _, _) = &polys[k];
            if !is_hole[*out_idx]
                && *out_area > *in_area * 1.02
                && pip(*cx, *cy, out_poly)
                && subpaths[*in_idx].has_fill == subpaths[*out_idx].has_fill
                && subpaths[*in_idx].fill_rgb == subpaths[*out_idx].fill_rgb
            {
                holes_of[*out_idx].push(*in_idx);
                is_hole[*in_idx] = true;
                break;
            }
        }
    }

    let ns = ["http", "://www.w3.org/2000/svg"].concat();
    let mut out = format!("<svg xmlns=\"{ns}\" width=\"{w:.4}pt\" height=\"{h:.4}pt\" viewBox=\"0 0 {w:.4} {h:.4}\">\n");
    for r in &rasters {
        let (rw, rh) = (r.max_x - r.min_x, r.max_y - r.min_y);
        if rw > 0.0 && rh > 0.0 {
            let _ = writeln!(
                out,
                "  <image x=\"{:.4}\" y=\"{:.4}\" width=\"{rw:.4}\" height=\"{rh:.4}\" preserveAspectRatio=\"none\" href=\"data:{};base64,{}\"/>",
                r.min_x, r.min_y, r.mime, r.b64
            );
        }
    }
    for (i, sp) in subpaths.iter().enumerate() {
        if is_hole[i] || sp.nodes.len() < 2 {
            continue;
        }
        if sp.nodes.len() == 2 {
            let c = sp.stroke_rgb.or(if sp.has_fill { Some(sp.fill_rgb) } else { None }).unwrap_or((0.0, 0.0, 0.0));
            let sw = if sp.stroke_width > 0.0 { sp.stroke_width } else { 0.75 };
            let _ = writeln!(
                out,
                "  <line x1=\"{:.4}\" y1=\"{:.4}\" x2=\"{:.4}\" y2=\"{:.4}\" stroke=\"{}\" stroke-width=\"{sw:.4}\"/>",
                sp.nodes[0].anchor.0,
                sp.nodes[0].anchor.1,
                sp.nodes[1].anchor.0,
                sp.nodes[1].anchor.1,
                hex_color(c)
            );
            continue;
        }
        let mut d = String::new();
        let mut push_ring = |nodes: &[Node]| {
            let segs = active_segs(nodes);
            let _ = write!(d, "M{:.4} {:.4}", nodes[0].anchor.0, nodes[0].anchor.1);
            for s in 0..segs {
                let c1 = nodes[s].handle_out;
                let nxt = &nodes[(s + 1) % nodes.len()];
                let _ = write!(d, " C{:.4} {:.4},{:.4} {:.4},{:.4} {:.4}", c1.0, c1.1, nxt.handle_in.0, nxt.handle_in.1, nxt.anchor.0, nxt.anchor.1);
            }
            d.push('Z');
        };
        push_ring(&sp.nodes);
        for &hi in &holes_of[i] {
            push_ring(&subpaths[hi].nodes);
        }
        let fill = if sp.has_fill { hex_color(sp.fill_rgb) } else { "none".to_string() };
        let stroke = match sp.stroke_rgb {
            Some(sc) if sp.stroke_width > 0.0 => format!(" stroke=\"{}\" stroke-width=\"{:.4}\"", hex_color(sc), sp.stroke_width),
            _ => String::new(),
        };
        let _ = writeln!(out, "  <path d=\"{d}\" fill=\"{fill}\" fill-rule=\"evenodd\"{stroke}/>");
    }
    out.push_str("</svg>\n");
    svg::read(Source::Borrowed(out.as_bytes()), reading)
}
