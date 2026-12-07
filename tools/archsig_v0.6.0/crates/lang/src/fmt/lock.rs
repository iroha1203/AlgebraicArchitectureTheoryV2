//! `archsig.lock` 正規フォーマッタ。

use crate::ast::lock::LockFile;
use crate::fmt::format_quoted;
use std::fmt::Write;

pub fn format_lock_file(lock: &LockFile) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "lock version {} {{", lock.version);
    for (idx, s) in lock.schemas.iter().enumerate() {
        if idx == 0 && (!lock.sources.is_empty() || lock.schemas.len() > 1) {
            // 連続配置
        }
        let _ = writeln!(
            out,
            "  schema {} version {} digest {};",
            s.name,
            s.version,
            format_quoted(&s.digest)
        );
    }
    for src in &lock.sources {
        if !lock.schemas.is_empty() || lock.sources.len() > 1 {
            out.push('\n');
        }
        let _ = writeln!(out, "  source {} {{", format_quoted(&src.path));
        let _ = writeln!(out, "    digest {};", format_quoted(&src.digest));
        let _ = writeln!(out, "    bytes {};", src.bytes);
        for anc in &src.anchors {
            let _ = writeln!(
                out,
                "    anchor {} byte_span {}..{} excerpt_digest {};",
                format_quoted(&anc.range_label),
                anc.start,
                anc.end,
                format_quoted(&anc.excerpt_digest)
            );
        }
        out.push_str("  }\n");
    }
    out.push_str("}\n");
    out
}
