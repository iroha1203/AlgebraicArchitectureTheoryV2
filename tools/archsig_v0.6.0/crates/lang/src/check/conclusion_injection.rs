//! 結論注入禁止識別子の決定論的検査（`definitions.md §1.5`）。

use crate::error::{LangError, LangResult};
use crate::span::{SourceFile, Span};

const EXACT_BLACKLIST: &[&str] = &[
    "residual_ideal",
    "empty_witness",
    "obstruction",
    "syzygy",
    "cohomology",
    "cech_defect",
    "invalidation_cone",
    "minimal_conflict_sets",
    "minimal_supports",
    "law_holds",
    "verdict",
    "proof_scope",
];

const FLAG_PREFIXES: &[&str] = &["is_", "has_"];

const FORBIDDEN_STEMS: &[&str] = &[
    "violation",
    "mismatch",
    "repairable",
    "obstruction",
    "refuted",
    "established",
    "undetermined",
    "satisfied",
    "valid",
    "invalid",
];

/// CamelCase 境界および `_` でトークン分割し、小文字 snake_case へ正規化する。
pub fn normalize_ident_snake(ident: &str) -> String {
    let chars: Vec<char> = ident.chars().collect();
    let mut tokens = Vec::new();
    let mut current = String::new();

    for (i, &ch) in chars.iter().enumerate() {
        if ch == '_' {
            if !current.is_empty() {
                tokens.push(std::mem::take(&mut current));
            }
            continue;
        }
        let prev = if i > 0 { Some(chars[i - 1]) } else { None };
        let next = chars.get(i + 1).copied();
        let is_camel_split = if ch.is_ascii_uppercase() {
            match prev {
                Some(p) if p.is_ascii_lowercase() || p.is_ascii_digit() => true,
                Some(p) if p.is_ascii_uppercase() => {
                    matches!(next, Some(n) if n.is_ascii_lowercase())
                }
                _ => false,
            }
        } else {
            false
        };
        if is_camel_split && !current.is_empty() {
            tokens.push(std::mem::take(&mut current));
        }
        current.push(ch.to_ascii_lowercase());
    }
    if !current.is_empty() {
        tokens.push(current);
    }
    tokens.join("_")
}

/// 識別子が結論注入禁止規則に違反するかを判定する（違反時は禁止理由を返す）。
pub fn detect_conclusion_injection(ident: &str) -> Option<&'static str> {
    let norm = normalize_ident_snake(ident);
    if EXACT_BLACKLIST.contains(&norm.as_str()) {
        return Some("matches conclusion-injection identifier blacklist");
    }
    for prefix in FLAG_PREFIXES {
        if let Some(rest) = norm.strip_prefix(prefix) {
            for stem in FORBIDDEN_STEMS {
                if rest.contains(stem) {
                    return Some("uses forbidden conclusion-flag prefix and stem");
                }
            }
        }
    }
    None
}

/// 宣言識別子を検査し、結論注入であれば `conclusion_injection` エラー（exit 65）を返す。
pub fn reject_conclusion_injection(
    ident: &str,
    decl_kind: &str,
    span: Span,
    files: &[SourceFile],
) -> LangResult<()> {
    if let Some(reason) = detect_conclusion_injection(ident) {
        let mut err = LangError::invalid(
            "conclusion_injection",
            format!(
                "identifier `{ident}` in {decl_kind} is forbidden ({reason}; normalized `{}`)",
                normalize_ident_snake(ident)
            ),
        )
        .with_span(span);
        if let Some(f) = files.get(span.file_id) {
            let lc = f.line_col(span.start);
            err = err.with_location(f.path.clone(), lc.line, lc.col);
        }
        return Err(err);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalizes_camel_and_snake_and_detects_blacklist() {
        assert_eq!(normalize_ident_snake("IsViolation"), "is_violation");
        assert_eq!(
            normalize_ident_snake("CheckViolationFlag"),
            "check_violation_flag"
        );
        assert_eq!(normalize_ident_snake("HTTPServer"), "http_server");

        assert!(detect_conclusion_injection("IsViolation").is_some());
        assert!(detect_conclusion_injection("is_violation").is_some());
        assert!(detect_conclusion_injection("has_mismatch").is_some());
        assert!(detect_conclusion_injection("is_repairable").is_some());
        assert!(detect_conclusion_injection("HasObstructionCount").is_some());
        assert!(detect_conclusion_injection("obstruction").is_some());
        assert!(detect_conclusion_injection("ResidualIdeal").is_some());
        assert!(detect_conclusion_injection("discount_cap").is_none());
        assert!(detect_conclusion_injection("InvoiceStatus").is_none());
    }
}
