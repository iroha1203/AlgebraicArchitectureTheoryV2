//! `archsig record --batch` の JSON / JSONL パースおよび厳格スキーマ・モード排他検査ヘルパ。

use crate::cmd_record::{
    parse_complete_where_cli, parse_expr_str, parse_remove_cli, parse_set_field_value,
    parse_source_anchor_cli, parse_type_ref_str, parse_value_expr_str, split_complete_where_target,
};
use archsig_ir::json_wire::parse_wire_json;
use archsig_ir::{IrError, IrResult, WireJson, WireJsonExt, WireJsonObject};
use archsig_lang::ast::archmap::{CompleteDecl, RemoveDecl, SourceAnchor, ValueExpr};
use archsig_lang::span::Span;

pub(crate) struct ParsedSetEntry {
    pub(crate) field: String,
    pub(crate) value_raw: String,
    pub(crate) value: ValueExpr,
    pub(crate) by_origin: Option<String>,
    pub(crate) anchor: Option<SourceAnchor>,
}

const KNOWN_ITEM_KEYS: &[&str] = &[
    "snapshot",
    "extends",
    "origin",
    "mode",
    "via",
    "at",
    "note",
    "interpretation",
    "trace",
    "on",
    "branch",
    "param",
    "params",
    "where",
    "observing",
    "entry",
    "entries",
    "subject",
    "owned_by",
    "candidate",
    "set",
    "alias",
    "aliases",
    "complete",
    "completes",
    "remove",
    "removes",
];

pub(crate) fn has_non_null_field(m: &WireJsonObject, key: &str) -> bool {
    !matches!(m.get(key), None | Some(WireJson::Null))
}

fn check_allowed_keys(
    obj: &WireJsonObject,
    allowed: &[&str],
    context: &str,
) -> IrResult<()> {
    for key in obj.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(IrError::usage(
                "unknown_batch_field",
                format!("{context}: unknown field `{key}`"),
            ));
        }
    }
    Ok(())
}

pub(crate) fn validate_batch_item_keys_and_modes(
    item: &WireJsonObject,
    item_no: usize,
) -> IrResult<()> {
    check_allowed_keys(item, KNOWN_ITEM_KEYS, &format!("batch item #{item_no}"))?;

    let has_interp = opt_str(item, "interpretation", item_no)?.is_some();
    let has_trace = opt_str(item, "trace", item_no)?.is_some();
    let is_cand = opt_bool(item, "candidate", item_no)?;
    let has_aliases = has_non_null_field(item, "alias") || has_non_null_field(item, "aliases");
    let has_complete =
        has_non_null_field(item, "complete") || has_non_null_field(item, "completes");
    let has_remove = has_non_null_field(item, "remove") || has_non_null_field(item, "removes");
    let has_snap_keys = has_non_null_field(item, "snapshot")
        || has_non_null_field(item, "extends")
        || has_non_null_field(item, "subject")
        || has_non_null_field(item, "owned_by")
        || is_cand
        || has_aliases
        || has_complete
        || has_remove;

    let mode_count = [has_interp, has_trace, has_snap_keys]
        .into_iter()
        .filter(|b| *b)
        .count();
    if mode_count > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            format!(
                "batch item #{item_no}: cannot mix snapshot (`snapshot`/`extends`/`subject`/`candidate`/`alias`/`complete`/`remove`), `interpretation`, and `trace` modes"
            ),
        ));
    }

    if has_interp {
        for forbidden in ["observing", "entry", "entries"] {
            if has_non_null_field(item, forbidden) {
                return Err(IrError::usage(
                    "conflicting_flags",
                    format!(
                        "batch item #{item_no}: `interpretation` cannot be combined with `{forbidden}`"
                    ),
                ));
            }
        }
    } else if has_trace {
        for forbidden in ["branch", "param", "params", "where", "set"] {
            if has_non_null_field(item, forbidden) {
                return Err(IrError::usage(
                    "conflicting_flags",
                    format!(
                        "batch item #{item_no}: `trace` cannot be combined with `{forbidden}`"
                    ),
                ));
            }
        }
    } else {
        for forbidden in [
            "on",
            "branch",
            "param",
            "params",
            "where",
            "observing",
            "entry",
            "entries",
        ] {
            if has_non_null_field(item, forbidden) {
                return Err(IrError::usage(
                    "conflicting_flags",
                    format!(
                        "batch item #{item_no}: snapshot item cannot use `{forbidden}` without `interpretation`/`trace`"
                    ),
                ));
            }
        }
        if is_cand && has_non_null_field(item, "owned_by") {
            return Err(IrError::usage(
                "conflicting_flags",
                format!("batch item #{item_no}: `candidate: true` cannot be combined with `owned_by`"),
            ));
        }
    }

    Ok(())
}

pub(crate) fn parse_batch_items(raw: &str) -> IrResult<Vec<WireJsonObject>> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    if let Ok(mut wire) = parse_wire_json(trimmed.as_bytes()) {
        return match &mut wire {
            WireJson::Arr(arr) => std::mem::take(arr)
                .into_iter()
                .enumerate()
                .map(|(i, v)| {
                    v.as_obj(&format!("batch item #{}", i + 1))
                        .cloned()
                        .map_err(|_| {
                            IrError::invalid(
                                "invalid_batch_item",
                                format!("batch item #{} must be a JSON object", i + 1),
                            )
                        })
                })
                .collect(),
            WireJson::Obj(map) => {
                let mut map = std::mem::take(map);
                let has_items = map.contains_key("items");
                let has_records = map.contains_key("records");
                if has_items || has_records {
                    if has_items && has_records {
                        return Err(IrError::usage(
                            "conflicting_batch_fields",
                            "batch wrapper cannot contain both `items` and `records`",
                        ));
                    }
                    check_allowed_keys(&map, &["items", "records"], "batch wrapper")?;
                    let Some(arr_v) = map.remove("items").or_else(|| map.remove("records")) else {
                        return Err(IrError::invalid(
                            "invalid_batch",
                            "batch `items`/`records` field missing",
                        ));
                    };
                    let arr = arr_v.as_arr("batch items").map_err(|_| {
                        IrError::invalid(
                            "invalid_batch",
                            "batch `items`/`records` field must be a JSON array",
                        )
                    })?;
                    return arr
                        .iter()
                        .enumerate()
                        .map(|(i, v)| {
                            v.as_obj(&format!("batch item #{}", i + 1))
                                .cloned()
                                .map_err(|_| {
                                    IrError::invalid(
                                        "invalid_batch_item",
                                        format!("batch item #{} must be a JSON object", i + 1),
                                    )
                                })
                        })
                        .collect();
                }
                Ok(vec![map])
            }
            _ => Err(IrError::invalid(
                "invalid_batch",
                "batch input must be a JSON object, array, or JSONL stream of objects",
            )),
        };
    }

    let mut out = Vec::new();
    for (line_no, line) in raw.lines().enumerate() {
        let lt = line.trim();
        if lt.is_empty() {
            continue;
        }
        let wire = parse_wire_json(lt.as_bytes()).map_err(|e| {
            IrError::invalid(
                "invalid_batch_item",
                format!("batch line {}: {}", line_no + 1, e.message),
            )
        })?;
        let Ok(m) = wire.as_obj("batch line") else {
            return Err(IrError::invalid(
                "invalid_batch_item",
                format!("batch line {} must be a JSON object", line_no + 1),
            ));
        };
        out.push(m.clone());
    }
    Ok(out)
}

pub(crate) fn opt_str<'a>(
    m: &'a WireJsonObject,
    key: &str,
    item_no: usize,
) -> IrResult<Option<&'a str>> {
    match m.get(key) {
        None | Some(WireJson::Null) => Ok(None),
        Some(WireJson::Str(s)) => Ok(Some(s.as_str())),
        _ => Err(IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: field `{key}` must be a string"),
        )),
    }
}

pub(crate) fn opt_bool(m: &WireJsonObject, key: &str, item_no: usize) -> IrResult<bool> {
    match m.get(key) {
        None | Some(WireJson::Null) => Ok(false),
        Some(WireJson::Bool(b)) => Ok(*b),
        _ => Err(IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: field `{key}` must be a boolean"),
        )),
    }
}

pub(crate) fn opt_str_list(
    m: &WireJsonObject,
    singular: &str,
    plural: &str,
    item_no: usize,
) -> IrResult<Vec<String>> {
    let mut out = Vec::new();
    for key in [singular, plural] {
        match m.get(key) {
            None | Some(WireJson::Null) => {}
            Some(WireJson::Str(s)) => out.push(s.clone()),
            Some(WireJson::Arr(arr)) => {
                for v in arr {
                    let WireJson::Str(s) = v else {
                        return Err(IrError::invalid(
                            "invalid_batch_item",
                            format!("batch item #{item_no}: `{key}` elements must be strings"),
                        ));
                    };
                    out.push(s.clone());
                }
            }
            _ => {
                return Err(IrError::invalid(
                    "invalid_batch_item",
                    format!("batch item #{item_no}: `{key}` must be string or array"),
                ));
            }
        }
    }
    Ok(out)
}

fn parse_batch_value_or_expr(raw: &str, allow_expr: bool) -> IrResult<ValueExpr> {
    match parse_value_expr_str(raw) {
        Ok(v) => Ok(v),
        Err(_) if allow_expr => {
            let _ = parse_expr_str(raw)?;
            Ok(ValueExpr {
                kind: archsig_lang::ast::archmap::ValueExprKind::Missing,
                span: Span::new(0, 0, 0),
            })
        }
        Err(err) => Err(err),
    }
}

pub(crate) fn parse_batch_sets(
    m: &WireJsonObject,
    item_no: usize,
    has_subject: bool,
    allow_expr: bool,
) -> IrResult<Vec<ParsedSetEntry>> {
    let Some(raw_set) = m.get("set") else {
        return Ok(Vec::new());
    };
    match raw_set {
        WireJson::Null => Ok(Vec::new()),
        WireJson::Arr(arr) => {
            let mut out = Vec::with_capacity(arr.len());
            for v in arr {
                let WireJson::Str(s) = v else {
                    return Err(IrError::invalid(
                        "invalid_batch_item",
                        format!("batch item #{item_no}: `set` array elements must be strings"),
                    ));
                };
                if has_subject {
                    let (field, val) = parse_set_field_value(s)?;
                    let (_, vraw) = s.split_once('=').unwrap_or(("", ""));
                    out.push(ParsedSetEntry {
                        field,
                        value_raw: vraw.trim().to_owned(),
                        value: val,
                        by_origin: None,
                        anchor: None,
                    });
                } else {
                    let (lhs, rhs) = s.split_once('=').ok_or_else(|| {
                        IrError::usage(
                            "invalid_set",
                            format!("batch item #{item_no}: expected `s.f=VAL`, got `{s}`"),
                        )
                    })?;
                    let rhs_trimmed = rhs.trim();
                    out.push(ParsedSetEntry {
                        field: lhs.trim().to_owned(),
                        value_raw: rhs_trimmed.to_owned(),
                        value: parse_batch_value_or_expr(rhs_trimmed, allow_expr)?,
                        by_origin: None,
                        anchor: None,
                    });
                }
            }
            Ok(out)
        }
        WireJson::Obj(obj) => {
            let mut out = Vec::with_capacity(obj.len());
            for (k, v) in obj {
                match v {
                    WireJson::Str(vraw) => {
                        let value = parse_batch_value_or_expr(vraw, allow_expr)?;
                        out.push(ParsedSetEntry {
                            field: k.clone(),
                            value_raw: vraw.clone(),
                            value,
                            by_origin: None,
                            anchor: None,
                        });
                    }
                    WireJson::Obj(fobj) => {
                        check_allowed_keys(
                            fobj,
                            &["value", "at", "origin"],
                            &format!("batch item #{item_no} `set.{k}`"),
                        )?;
                        let vraw = opt_str(fobj, "value", item_no)?.ok_or_else(|| {
                            IrError::invalid(
                                "invalid_batch_item",
                                format!("batch item #{item_no}: `set.{k}` object requires string `value`"),
                            )
                        })?;
                        let at = opt_str(fobj, "at", item_no)?
                            .map(parse_source_anchor_cli)
                            .transpose()?;
                        let by_o = opt_str(fobj, "origin", item_no)?.map(str::to_owned);
                        let value = parse_batch_value_or_expr(vraw, allow_expr)?;
                        out.push(ParsedSetEntry {
                            field: k.clone(),
                            value_raw: vraw.to_owned(),
                            value,
                            by_origin: by_o,
                            anchor: at,
                        });
                    }
                    other => {
                        let vraw = other.to_canonical_json_line();
                        let value = parse_value_expr_str(&vraw)?;
                        out.push(ParsedSetEntry {
                            field: k.clone(),
                            value_raw: vraw,
                            value,
                            by_origin: None,
                            anchor: None,
                        });
                    }
                }
            }
            Ok(out)
        }
        _ => Err(IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: `set` must be an object or array"),
        )),
    }
}

pub(crate) fn parse_batch_completes(
    m: &WireJsonObject,
    item_no: usize,
    default_origin: &str,
    default_anchor: &Option<SourceAnchor>,
    sp: Span,
) -> IrResult<Vec<CompleteDecl>> {
    let mut out = Vec::new();
    for key in ["complete", "completes"] {
        match m.get(key) {
            None | Some(WireJson::Null) => {}
            Some(WireJson::Str(s)) => {
                out.push(parse_batch_complete_str(
                    s,
                    default_origin,
                    default_anchor.clone(),
                    sp,
                )?);
            }
            Some(WireJson::Obj(obj)) => {
                out.push(parse_batch_complete_obj(
                    obj,
                    item_no,
                    default_origin,
                    default_anchor.clone(),
                    sp,
                )?);
            }
            Some(WireJson::Arr(arr)) => {
                for v in arr {
                    match v {
                        WireJson::Str(s) => out.push(parse_batch_complete_str(
                            s,
                            default_origin,
                            default_anchor.clone(),
                            sp,
                        )?),
                        WireJson::Obj(obj) => out.push(parse_batch_complete_obj(
                            obj,
                            item_no,
                            default_origin,
                            default_anchor.clone(),
                            sp,
                        )?),
                        _ => {
                            return Err(IrError::invalid(
                                "invalid_batch_item",
                                format!(
                                    "batch item #{item_no}: `complete` entries must be string or object"
                                ),
                            ));
                        }
                    }
                }
            }
            _ => {
                return Err(IrError::invalid(
                    "invalid_batch_item",
                    format!("batch item #{item_no}: `{key}` must be string, object, or array"),
                ));
            }
        }
    }
    Ok(out)
}

fn parse_batch_complete_str(
    raw: &str,
    origin: &str,
    anchor: Option<SourceAnchor>,
    span: Span,
) -> IrResult<CompleteDecl> {
    let trimmed = raw.trim();
    let (ty_raw, filter_field, filter_subject) =
        if let Some((lhs, rhs)) = split_complete_where_target(trimmed) {
            let (f, s) = parse_complete_where_cli(rhs)?;
            (lhs, Some(f), Some(s))
        } else {
            (trimmed, None, None)
        };
    Ok(CompleteDecl {
        ty: parse_type_ref_str(ty_raw)?,
        filter_field,
        filter_subject,
        by_origin: origin.to_owned(),
        anchor,
        span,
    })
}

fn parse_batch_complete_obj(
    obj: &WireJsonObject,
    item_no: usize,
    default_origin: &str,
    default_anchor: Option<SourceAnchor>,
    span: Span,
) -> IrResult<CompleteDecl> {
    check_allowed_keys(
        obj,
        &["type", "where", "origin", "at"],
        &format!("batch item #{item_no} complete"),
    )?;
    let ty_raw = opt_str(obj, "type", item_no)?.ok_or_else(|| {
        IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: complete object requires `type`"),
        )
    })?;
    let (filter_field, filter_subject) = match opt_str(obj, "where", item_no)? {
        Some(w) => {
            let (f, s) = parse_complete_where_cli(w)?;
            (Some(f), Some(s))
        }
        None => (None, None),
    };
    let by_origin = opt_str(obj, "origin", item_no)?
        .unwrap_or(default_origin)
        .to_owned();
    let anchor = opt_str(obj, "at", item_no)?
        .map(parse_source_anchor_cli)
        .transpose()?
        .or(default_anchor);
    Ok(CompleteDecl {
        ty: parse_type_ref_str(ty_raw)?,
        filter_field,
        filter_subject,
        by_origin,
        anchor,
        span,
    })
}

pub(crate) fn parse_batch_removes(
    m: &WireJsonObject,
    item_no: usize,
    origin_opt: Option<&str>,
) -> IrResult<Vec<RemoveDecl>> {
    let mut out = Vec::new();
    for key in ["remove", "removes"] {
        match m.get(key) {
            None | Some(WireJson::Null) => {}
            Some(WireJson::Str(s)) => out.push(parse_remove_cli(s, origin_opt)?),
            Some(WireJson::Obj(obj)) => out.push(parse_remove_obj(obj, item_no, origin_opt)?),
            Some(WireJson::Arr(arr)) => {
                for v in arr {
                    match v {
                        WireJson::Str(s) => out.push(parse_remove_cli(s, origin_opt)?),
                        WireJson::Obj(obj) => out.push(parse_remove_obj(obj, item_no, origin_opt)?),
                        _ => {
                            return Err(IrError::invalid(
                                "invalid_batch_item",
                                format!(
                                    "batch item #{item_no}: `remove` entries must be string or object"
                                ),
                            ));
                        }
                    }
                }
            }
            _ => {
                return Err(IrError::invalid(
                    "invalid_batch_item",
                    format!("batch item #{item_no}: `{key}` must be string, object, or array"),
                ));
            }
        }
    }
    Ok(out)
}

fn parse_remove_obj(
    obj: &WireJsonObject,
    item_no: usize,
    origin_opt: Option<&str>,
) -> IrResult<RemoveDecl> {
    check_allowed_keys(
        obj,
        &["kind", "target", "origin"],
        &format!("batch item #{item_no} remove"),
    )?;
    let kind = opt_str(obj, "kind", item_no)?.ok_or_else(|| {
        IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: remove object requires `kind`"),
        )
    })?;
    let target = opt_str(obj, "target", item_no)?.ok_or_else(|| {
        IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: remove object requires `target`"),
        )
    })?;
    let by_o = opt_str(obj, "origin", item_no)?.or(origin_opt);
    parse_remove_cli(&format!("{kind} {target}"), by_o)
}
