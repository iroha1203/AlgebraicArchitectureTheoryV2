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

/// 統一 DSL の `LowerIdent`（`[a-z][A-Za-z0-9_]*` かつ小文字予約語でない）を満たすか検査する。
pub fn is_valid_lower_ident(id: &str) -> bool {
    let mut bytes = id.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_lowercase()
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !archsig_lang::lexer::is_lower_keyword(id)
}

/// 統一 DSL の `UpperIdent`（`[A-Z][A-Za-z0-9_]*` かつ組み込み型名でない）を満たすか検査する。
pub fn is_valid_upper_ident(seg: &str) -> bool {
    let mut bytes = seg.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_uppercase()
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !archsig_lang::lexer::is_builtin_type_name(seg)
}

/// 統一 DSL のエンティティ修飾名 `Schema.Entity`（`UpperIdent(.UpperIdent)+`、最低 2 セグメント）を検査する。
pub fn is_valid_entity_qname(qname: &str) -> bool {
    let mut count = 0usize;
    for seg in qname.split('.') {
        if !is_valid_upper_ident(seg) {
            return false;
        }
        count += 1;
    }
    count >= 2
}

/// 統一 DSL の `TypeRef`（単名 `UpperIdent` または修飾名 `UpperIdent(.UpperIdent)+`）を検査する。
pub fn is_valid_type_ref(tref: &str) -> bool {
    let mut count = 0usize;
    for seg in tref.split('.') {
        if !is_valid_upper_ident(seg) {
            return false;
        }
        count += 1;
    }
    count >= 1
}

/// 統一 DSL のフィールド修飾名 `Schema.Entity.field`（`UpperIdent(.UpperIdent)+.FieldKey`、最低 3 セグメント）を検査する。
pub fn is_valid_field_qname(qname: &str) -> bool {
    let segs: Vec<&str> = qname.split('.').collect();
    let Some((last, prefix)) = segs.split_last() else {
        return false;
    };
    prefix.len() >= 2
        && prefix.iter().all(|s| is_valid_upper_ident(s))
        && archsig_lang::lexer::is_valid_field_key(last)
}

/// 統一 DSL の法宣言修飾名 `Law.decl`（`UpperIdent(.UpperIdent)*.LowerIdent`、最低 2 セグメント）を検査する。
pub fn is_valid_member_qname(qname: &str) -> bool {
    let segs: Vec<&str> = qname.split('.').collect();
    let Some((last, prefix)) = segs.split_last() else {
        return false;
    };
    !prefix.is_empty()
        && prefix.iter().all(|s| is_valid_upper_ident(s))
        && is_valid_lower_ident(last)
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
        assert!(is_valid_lower_ident("tla_cand_a"));
        assert!(!is_valid_lower_ident("snap-1"));
        assert!(!is_valid_lower_ident("BadId"));
        assert!(!is_valid_lower_ident("snapshot"));
        assert!(!is_valid_lower_ident("bad/id"));
        assert!(is_valid_upper_ident("SafeRules"));
        assert!(!is_valid_upper_ident("safeRules"));
        assert!(!is_valid_upper_ident("Z"));
        assert!(!is_valid_upper_ident("Bool"));
        assert!(!is_valid_upper_ident("Option"));
        assert!(is_valid_entity_qname("S.Acct"));
        assert!(!is_valid_entity_qname("s.acct"));
        assert!(!is_valid_entity_qname("S.Option"));
        assert!(!is_valid_entity_qname("Acct"));
        assert!(is_valid_type_ref("TlcCheckRecord"));
        assert!(is_valid_type_ref("S.TlcCheckRecord"));
        assert!(!is_valid_type_ref("Z"));
        assert!(!is_valid_type_ref("S.Bool"));
        assert!(!is_valid_type_ref("s.acct"));
        assert!(!is_valid_type_ref("ClaimModel..Bad"));
        assert!(is_valid_field_qname("S.Acct.bal"));
        assert!(!is_valid_field_qname("s.acct.bal"));
        assert!(!is_valid_field_qname("S.Z.bal"));
        assert!(!is_valid_field_qname("S.Acct"));
        assert!(is_valid_member_qname("Rules.inc"));
        assert!(!is_valid_member_qname("rules.inc"));
        assert!(!is_valid_member_qname("Map.inc"));
    }
}
