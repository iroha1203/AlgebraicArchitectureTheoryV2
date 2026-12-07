//! TLA+ / ArchMap 識別子・予約語退避・QName / TypeRef 検証。

use std::collections::BTreeSet;

/// TLA+ 標準組み込みモジュール名。
pub const TLA_STDLIB_MODULES: &[&str] = &[
    "Naturals",
    "Integers",
    "Reals",
    "Sequences",
    "FiniteSets",
    "Bags",
    "TLC",
    "TLCExt",
    "_TLCTrace",
    "_TETrace",
    "_JsonTrace",
    "Peano",
    "ProtoReals",
    "Randomization",
    "Json",
    "IOUtils",
    "Toolbox",
];

/// TLA+ / TLA+2 予約語およびトップレベル予約識別子集合。
pub const TLA_RESERVED_IDENTS: &[&str] = &[
    "ACTION",
    "ASSUME",
    "ASSUMPTION",
    "AXIOM",
    "BOOLEAN",
    "BY",
    "CASE",
    "CHOOSE",
    "CONSTANT",
    "CONSTANTS",
    "COROLLARY",
    "DEF",
    "DEFINE",
    "DEFS",
    "DOMAIN",
    "ELSE",
    "ENABLED",
    "EXCEPT",
    "EXTENDS",
    "FALSE",
    "HAVE",
    "HIDE",
    "IF",
    "IN",
    "INSTANCE",
    "Int",
    "Init",
    "LAMBDA",
    "LEMMA",
    "LET",
    "LOCAL",
    "MODULE",
    "NEW",
    "Nat",
    "Next",
    "OBVIOUS",
    "OMITTED",
    "ONLY",
    "OTHER",
    "PICK",
    "PROOF",
    "PROPOSITION",
    "PROVE",
    "QED",
    "RECURSIVE",
    "STATE",
    "STRING",
    "SUBSET",
    "SUFFICES",
    "Spec",
    "TAKE",
    "TEMPORAL",
    "THEN",
    "THEOREM",
    "TRUE",
    "TypeOK",
    "UNCHANGED",
    "UNION",
    "USE",
    "VARIABLE",
    "VARIABLES",
    "WITH",
    "WITNESS",
    "vars",
];

pub fn is_tla_reserved_ident(name: &str) -> bool {
    TLA_RESERVED_IDENTS.contains(&name) || name.starts_with("WF_") || name.starts_with("SF_")
}

/// TLA+ 識別子として安全な名前へ写し、`used` と衝突しない一意名を割り当てる。
pub fn allocate_tla_ident(raw: &str, prefix: &str, used: &mut BTreeSet<String>) -> String {
    let valid_chars = raw.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && raw.bytes().next().is_some_and(|b| b.is_ascii_alphabetic());
    let base = if valid_chars && !is_tla_reserved_ident(raw) {
        raw.to_owned()
    } else {
        let cleaned: String = raw
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '_' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        format!("{prefix}{cleaned}")
    };
    if !is_tla_reserved_ident(&base) && used.insert(base.clone()) {
        return base;
    }
    let stem = if is_tla_reserved_ident(&format!("{base}_1")) {
        let prefixed = format!("{prefix}{base}");
        if !is_tla_reserved_ident(&prefixed) && used.insert(prefixed.clone()) {
            return prefixed;
        }
        prefixed
    } else {
        base
    };
    let mut n: usize = 1;
    loop {
        let cand = format!("{stem}_{n}");
        if !is_tla_reserved_ident(&cand) && used.insert(cand.clone()) {
            return cand;
        }
        n += 1;
    }
}

pub fn is_valid_tla_module_name(name: &str) -> bool {
    !name.is_empty()
        && name.bytes().next().is_some_and(|b| b.is_ascii_alphabetic())
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !is_tla_reserved_ident(name)
        && !TLA_STDLIB_MODULES.contains(&name)
}

/// ArchMap `Id` 規則（`[A-Za-z][A-Za-z0-9_-]*`）を満たすか検査する。
pub fn is_valid_archmap_id(id: &str) -> bool {
    let mut bytes = id.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_alphabetic()
        && bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
}

fn is_valid_ident_seg(seg: &str) -> bool {
    let mut bytes = seg.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_alphabetic() && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// 修飾名 `Seg.Seg...`（最低 2 セグメント）を検査する。
pub fn is_valid_qname(qname: &str) -> bool {
    let mut count = 0usize;
    for seg in qname.split('.') {
        if !is_valid_ident_seg(seg) {
            return false;
        }
        count += 1;
    }
    count >= 2
}

/// 統一 DSL の `TypeRef`（単名 `Entity` または修飾名 `Schema.Entity`）を検査する。
pub fn is_valid_type_ref(tref: &str) -> bool {
    let mut count = 0usize;
    for seg in tref.split('.') {
        if !is_valid_ident_seg(seg) {
            return false;
        }
        count += 1;
    }
    count >= 1
}

pub fn sanitize_id(raw: &str) -> String {
    raw.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn allocate_tla_ident_and_validators_work() {
        let mut used = BTreeSet::from(["MyMod".to_owned()]);
        assert_eq!(allocate_tla_ident("count", "v_", &mut used), "count");
        assert_eq!(allocate_tla_ident("count", "p_", &mut used), "count_1");
        assert_eq!(allocate_tla_ident("vars", "v_", &mut used), "v_vars");
        assert_eq!(allocate_tla_ident("WF", "p_", &mut used), "WF");
        assert_eq!(allocate_tla_ident("WF", "p_", &mut used), "p_WF");
        assert_eq!(allocate_tla_ident("WF", "p_", &mut used), "p_WF_1");
        assert_eq!(allocate_tla_ident("MyMod", "v_", &mut used), "MyMod_1");

        assert!(is_valid_tla_module_name("ClaimMod_1"));
        assert!(!is_valid_tla_module_name("Integers"));
        assert!(!is_valid_tla_module_name("TypeOK"));
        assert!(is_valid_archmap_id("tla_cand_a"));
        assert!(is_valid_archmap_id("snap-1"));
        assert!(!is_valid_archmap_id("bad/id"));
        assert!(is_valid_qname("ClaimModel.TlaCheckRecord"));
        assert!(!is_valid_qname("TlaCheckRecord"));
        assert!(is_valid_type_ref("TlcCheckRecord"));
        assert!(is_valid_type_ref("ClaimModel.TlcCheckRecord"));
        assert!(!is_valid_type_ref("ClaimModel..Bad"));
    }
}
