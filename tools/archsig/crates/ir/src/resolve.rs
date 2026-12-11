//! IR 宣言マップ（完全修飾名またはモジュール接尾辞による短縮名）の一元解決。

use crate::{IrError, IrResult};
use std::collections::BTreeMap;

/// `BTreeMap<String, T>` から完全修飾名 `key`、または `.short_name` 一意一致で宣言を引く。
pub fn resolve_named_decl<'a, T>(
    map: &'a BTreeMap<String, T>,
    key: &str,
    kind: &str,
) -> IrResult<(&'a String, &'a T)> {
    resolve_named_decl_fmt(map, key, kind, kind, None)
}

/// エラーコード種別・ラベル文言・曖昧一致ヒント接尾辞を指定して宣言を引く。
pub fn resolve_named_decl_fmt<'a, T>(
    map: &'a BTreeMap<String, T>,
    key: &str,
    code_kind: &str,
    label: &str,
    ambiguous_hint: Option<&str>,
) -> IrResult<(&'a String, &'a T)> {
    if let Some((k, v)) = map.get_key_value(key) {
        return Ok((k, v));
    }
    let mut matches = map
        .iter()
        .filter(|(q, _)| q.rsplit_once('.').is_some_and(|(_, short)| short == key));
    match (matches.next(), matches.next()) {
        (Some(pair), None) => Ok(pair),
        (None, _) => Err(IrError::usage(
            format!("unknown_{code_kind}"),
            format!("unknown {label} `{key}`"),
        )),
        (Some(_), Some(_)) => {
            let msg = match ambiguous_hint {
                Some(hint) => format!("ambiguous {label} `{key}`; {hint}"),
                None => format!("ambiguous {label} `{key}`"),
            };
            Err(IrError::usage(format!("ambiguous_{code_kind}"), msg))
        }
    }
}

/// 完全一致 → `{module}.{key}` → 短縮名一意一致の 3 段優先順で宣言を引く。
pub fn resolve_named_decl_in_module<'a, T>(
    map: &'a BTreeMap<String, T>,
    module: &str,
    key: &str,
    kind: &str,
) -> IrResult<(&'a String, &'a T)> {
    if let Some((k, v)) = map.get_key_value(key) {
        return Ok((k, v));
    }
    if !module.is_empty() {
        let qn = format!("{module}.{key}");
        if let Some((k, v)) = map.get_key_value(&qn) {
            return Ok((k, v));
        }
    }
    resolve_named_decl(map, key, kind)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolve_named_decl_handles_exact_short_ambiguous_and_module_priority() {
        let mut map = BTreeMap::new();
        map.insert("M1.inv".to_owned(), 10);
        map.insert("M2.inv".to_owned(), 20);
        map.insert("M2.unique".to_owned(), 30);

        // exact
        assert_eq!(resolve_named_decl(&map, "M1.inv", "inv").unwrap().1, &10);
        // unique short
        assert_eq!(resolve_named_decl(&map, "unique", "inv").unwrap().1, &30);
        // ambiguous short + code & hint
        let err = resolve_named_decl_fmt(
            &map,
            "inv",
            "target",
            "invariant",
            Some("use `Module.name`"),
        )
        .unwrap_err();
        assert_eq!(err.code, "ambiguous_target");
        assert!(
            err.message
                .contains("ambiguous invariant `inv`; use `Module.name`")
        );
        // module priority
        assert_eq!(
            resolve_named_decl_in_module(&map, "M2", "inv", "inv")
                .unwrap()
                .1,
            &20
        );
        // unknown
        let err2 = resolve_named_decl(&map, "missing", "expose").unwrap_err();
        assert_eq!(err2.code, "unknown_expose");
    }
}
