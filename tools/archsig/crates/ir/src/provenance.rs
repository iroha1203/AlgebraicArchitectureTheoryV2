//! 由来の正規参照・1-based 行番号逆写像・統一 `Location[]` 型（`results.md §2.3` / `computations.md §1`）。

use crate::error::IrResult;
use crate::json_wire::{WireJson, WireJsonExt, req_field};
use archsig_lang::ast::archmap::{OriginKind, OriginMode};
use archsig_lang::ast::lock::{LockAnchorEntry, LockFile};
use archsig_lang::check::archmap::CheckedOrigin;
use archsig_lang::source_cache::SourceFileCache;
use archsig_lang::span::SourceFile;
use std::path::Path;

/// IR 内の要素に紐づくソース参照・ロック済みバイト範囲・行範囲。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProvenanceRef {
    pub origin_id: String,
    pub origin_mode: OriginMode,
    pub origin_kind: OriginKind,
    pub anchor_path: Option<String>,
    pub range_label: Option<String>,
    pub byte_span: Option<(usize, usize)>,
    pub line_start: Option<usize>,
    pub line_end: Option<usize>,
}

/// 出力封筒 `findings[].locations[]` 用の 1-based 実コード位置（`results.md §1, §2.3`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceLocation {
    pub path: String,
    pub line_start: usize,
    pub line_end: usize,
    pub origin_id: String,
    pub origin_mode: OriginMode,
    pub origin_kind: OriginKind,
}

impl SourceLocation {
    pub fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            ("path", WireJson::Str(self.path.clone())),
            ("line_start", WireJson::Nat(self.line_start as u64)),
            ("line_end", WireJson::Nat(self.line_end as u64)),
            ("origin_id", WireJson::Str(self.origin_id.clone())),
            (
                "origin_mode",
                WireJson::Str(self.origin_mode.as_str().to_owned()),
            ),
            (
                "origin_kind",
                WireJson::Str(self.origin_kind.as_str().to_owned()),
            ),
        ])
    }

    pub fn from_wire_json(v: &WireJson) -> IrResult<Self> {
        let obj = v.as_obj("SourceLocation")?;
        let path = req_field(obj, "path", "SourceLocation")?
            .as_str("SourceLocation.path")?
            .to_owned();
        let line_start = req_field(obj, "line_start", "SourceLocation")?
            .as_usize("SourceLocation.line_start")?;
        let line_end =
            req_field(obj, "line_end", "SourceLocation")?.as_usize("SourceLocation.line_end")?;
        let origin_id = req_field(obj, "origin_id", "SourceLocation")?
            .as_str("SourceLocation.origin_id")?
            .to_owned();
        let mode_s = req_field(obj, "origin_mode", "SourceLocation")?
            .as_str("SourceLocation.origin_mode")?;
        let kind_s = req_field(obj, "origin_kind", "SourceLocation")?
            .as_str("SourceLocation.origin_kind")?;
        let origin_mode = parse_origin_mode(mode_s)?;
        let origin_kind = parse_origin_kind(kind_s)?;
        Ok(Self {
            path,
            line_start,
            line_end,
            origin_id,
            origin_mode,
            origin_kind,
        })
    }
}

/// 構築済み `SourceFile` 上で `[start, end)` 半開バイト範囲を 1-based 両端包含 `(line_start, line_end)` へ逆写像する。
pub fn byte_span_to_line_range_in_source(
    sf: &SourceFile,
    start: usize,
    end: usize,
) -> Option<(usize, usize)> {
    let text = &sf.text;
    let bytes = text.as_bytes();
    if start > end
        || end > bytes.len()
        || !text.is_char_boundary(start)
        || !text.is_char_boundary(end)
    {
        return None;
    }
    let total_lines = sf.line_count();
    if total_lines == 0 {
        return Some((1, 1));
    }
    let ls = sf.line_col(start).line.min(total_lines);
    let mut end_probe = if end > start { end - 1 } else { start };
    while end_probe > start && !text.is_char_boundary(end_probe) {
        end_probe -= 1;
    }
    let le = sf.line_col(end_probe).line.max(ls).min(total_lines);
    Some((ls, le))
}

/// `[start, end)` 半開バイト範囲を 1-based 両端包含 `(line_start, line_end)` へ逆写像する。
pub fn byte_span_to_line_range(text: &str, start: usize, end: usize) -> Option<(usize, usize)> {
    let sf = SourceFile::new(0, "<mem>".to_owned(), text.to_owned());
    byte_span_to_line_range_in_source(&sf, start, end)
}

/// `CheckedOrigin`・任意の `LockFile`・任意のワークスペース `root_dir` から `ProvenanceRef` を解決する。
pub fn resolve_provenance(
    origin: &CheckedOrigin,
    lock: Option<&LockFile>,
    root_dir: Option<&Path>,
) -> IrResult<ProvenanceRef> {
    resolve_provenance_with_anchor(origin, None, lock, root_dir)
}

/// キャッシュ付き `CheckedOrigin` 由来の解決。
pub fn resolve_provenance_cached(
    origin: &CheckedOrigin,
    lock: Option<&LockFile>,
    root_dir: Option<&Path>,
    source_cache: Option<&mut SourceFileCache>,
) -> IrResult<ProvenanceRef> {
    resolve_provenance_with_anchor_cached(origin, None, lock, root_dir, source_cache)
}

/// `CheckedOrigin` と任意の事実側 `@ SourceAnchor` 上書きから `ProvenanceRef` を解決する。
pub fn resolve_provenance_with_anchor(
    origin: &CheckedOrigin,
    anchor_override: Option<&archsig_lang::ast::archmap::SourceAnchor>,
    lock: Option<&LockFile>,
    root_dir: Option<&Path>,
) -> IrResult<ProvenanceRef> {
    resolve_provenance_with_anchor_cached(origin, anchor_override, lock, root_dir, None)
}

/// キャッシュ付き `CheckedOrigin` + `@ SourceAnchor` 由来の解決。
pub fn resolve_provenance_with_anchor_cached(
    origin: &CheckedOrigin,
    anchor_override: Option<&archsig_lang::ast::archmap::SourceAnchor>,
    lock: Option<&LockFile>,
    root_dir: Option<&Path>,
    source_cache: Option<&mut SourceFileCache>,
) -> IrResult<ProvenanceRef> {
    let Some(anc) = anchor_override.or(origin.anchor.as_ref()) else {
        return Ok(ProvenanceRef {
            origin_id: origin.id.clone(),
            origin_mode: origin.mode,
            origin_kind: origin.kind,
            anchor_path: None,
            range_label: None,
            byte_span: None,
            line_start: None,
            line_end: None,
        });
    };
    let declared_label = Some(match (anc.line_start, anc.line_end) {
        (Some(s), Some(e)) => format!("{s}-{e}"),
        (Some(s), None) => format!("{s}-{s}"),
        (None, _) => "file".to_owned(),
    });
    let locked_entry =
        lock.and_then(|l| find_locked_anchor(l, &anc.path, anc.line_start, anc.line_end));
    let mut byte_span = locked_entry.map(|e| (e.start, e.end));
    let mut line_start = anc.line_start;
    let mut line_end = anc.line_end.or(anc.line_start);

    if let Some(root) = root_dir {
        let cached_sf = if let Some(cache) = source_cache {
            match cache.get_or_load_opt(root, &anc.path) {
                Ok(opt) => opt.map(|c| c.source),
                Err(err) if err.code == "symlink_forbidden" || err.code == "input_too_large" => {
                    return Err(err.into());
                }
                Err(_) => None,
            }
        } else {
            let rel_res: IrResult<String> = (|| {
                let full = archsig_lang::check::resolve_rel_path(root, &anc.path)?;
                archsig_common::fs::reject_symlink_rel(root, &anc.path)
                    .map_err(crate::error::fs_err_to_ir)?;
                archsig_common::fs::read_no_symlink(&full).map_err(crate::error::fs_err_to_ir)
            })();
            match rel_res {
                Ok(text) => Some(std::sync::Arc::new(SourceFile::new(
                    0,
                    anc.path.clone(),
                    text,
                ))),
                Err(err) if err.code == "symlink_rejected" || err.code == "input_too_large" => {
                    return Err(err);
                }
                Err(_) => None,
            }
        };
        if let Some(sf) = cached_sf {
            if let Some((bs, be)) = byte_span {
                // NOTE (#8633): ロック済み `byte_span` の抜粋が現行ファイルと一致する場合（または
                // ファイル全体アンカーで明示行範囲がない場合）のみバイト範囲から行範囲を逆写像する。
                // `line_shifted` / `stale_content` 等の未追従ファイルへ旧 `byte_span` を再投影すると
                // 宣言行範囲とも移動先行範囲とも異なる誤った行番号になるため、宣言済み行範囲を保持する。
                let excerpt_fresh = locked_entry.is_none_or(|entry| {
                    sf.text.as_bytes().get(bs..be).is_some_and(|slice| {
                        archsig_common::canonical::sha256_digest(slice) == entry.excerpt_digest
                    })
                });
                if (excerpt_fresh || line_start.is_none())
                    && let Some((ls, le)) = byte_span_to_line_range_in_source(&sf, bs, be)
                {
                    line_start = Some(ls);
                    line_end = Some(le);
                }
            } else if let (Some(ls), Some(le)) = (line_start, line_end) {
                if let Ok((bs, be)) = sf.line_range_byte_span(ls, le) {
                    byte_span = Some((bs, be));
                }
            } else {
                let lc = sf.line_count().max(1);
                line_start = Some(1);
                line_end = Some(lc);
                byte_span = Some((0, sf.text.len()));
            }
        }
    }

    Ok(ProvenanceRef {
        origin_id: origin.id.clone(),
        origin_mode: origin.mode,
        origin_kind: origin.kind,
        anchor_path: Some(anc.path.clone()),
        range_label: declared_label,
        byte_span,
        line_start,
        line_end,
    })
}

pub fn provenance_to_location(p: &ProvenanceRef) -> Option<SourceLocation> {
    let path = p.anchor_path.as_ref()?;
    let line_start = p.line_start?;
    let line_end = p.line_end.unwrap_or(line_start);
    Some(SourceLocation {
        path: path.clone(),
        line_start,
        line_end,
        origin_id: p.origin_id.clone(),
        origin_mode: p.origin_mode,
        origin_kind: p.origin_kind,
    })
}

fn find_locked_anchor<'a>(
    lock: &'a LockFile,
    path: &str,
    line_start: Option<usize>,
    line_end: Option<usize>,
) -> Option<&'a LockAnchorEntry> {
    let range_label = match (line_start, line_end) {
        (Some(s), Some(e)) => format!("{s}-{e}"),
        (Some(s), None) => format!("{s}-{s}"),
        (None, _) => "file".to_owned(),
    };
    let src = lock.sources.iter().find(|s| s.path == path)?;
    src.anchors.iter().find(|a| a.range_label == range_label)
}

fn parse_origin_mode(s: &str) -> IrResult<OriginMode> {
    OriginMode::parse(s).ok_or_else(|| {
        crate::error::IrError::invalid("invalid_json", format!("unknown origin_mode `{s}`"))
    })
}

fn parse_origin_kind(s: &str) -> IrResult<OriginKind> {
    OriginKind::parse(s).ok_or_else(|| {
        crate::error::IrError::invalid("invalid_json", format!("unknown origin_kind `{s}`"))
    })
}
