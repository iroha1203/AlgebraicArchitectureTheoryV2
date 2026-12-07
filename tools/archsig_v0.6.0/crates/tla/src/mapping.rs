//! `archsig.tla-mapping/1` JSON の厳格パース・バージョン先行判定・不変条件検証。

use crate::TLA_MAPPING_FORMAT;
use crate::ident::{
    is_valid_entity_qname, is_valid_field_qname, is_valid_lower_ident, is_valid_member_qname,
    is_valid_tla_module_name, is_valid_type_ref, is_valid_upper_ident,
};
use archsig_ir::json_wire::{parse_wire_json, req_field};
use archsig_ir::store::HandleRef;
use archsig_ir::{IrError, IrResult, RESPONSE_SEMANTICS, WireJson, WireJsonExt};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MappingVar {
    pub archsig_field: String,
    pub short_field: String,
    pub tla_var: String,
    pub ty: String,
    pub variants: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedMapping {
    pub module: String,
    pub law_module: String,
    pub snapshot: String,
    pub subject: String,
    pub source_handle: Option<String>,
    pub entity: String,
    pub source_origin_mode: String,
    pub correspondence_kind: String,
    pub bounded_variable_count: u64,
    pub variables: Vec<MappingVar>,
    pub inv_to_law: BTreeMap<String, String>,
    pub assumptions: Vec<String>,
}

const ALLOWED_KEYS: &[&str] = &[
    "format",
    "semantics",
    "module",
    "law_module",
    "snapshot",
    "subject",
    "source_handle",
    "entity",
    "source_origin_mode",
    "correspondence_kind",
    "bounded_variable_count",
    "check_deadlock",
    "digests",
    "variables",
    "actions",
    "invariants",
    "excluded_optional_invariants",
    "assumptions",
];

const REQ_DIGESTS: &[&str] = &[
    "law_model_digest",
    "archmap_model_digest",
    "tla_bytes_digest",
    "cfg_bytes_digest",
];

pub fn parse_mapping_bytes(bytes: &[u8]) -> IrResult<ParsedMapping> {
    let wire = parse_wire_json(bytes)?;
    let obj = wire.as_obj("tla-mapping")?;

    // `format` / `semantics` はスキーマ検査より先に判定し、未対応版は exit 69 で停止する
    let format = req_field(obj, "format", "tla-mapping")?.as_str("tla-mapping.format")?;
    if format != TLA_MAPPING_FORMAT {
        return Err(IrError::unsupported(
            "unsupported_mapping_format",
            format!("unsupported tla-mapping format `{format}` (expected `{TLA_MAPPING_FORMAT}`)"),
        ));
    }
    match obj.get("semantics") {
        Some(WireJson::Str(s)) if s == RESPONSE_SEMANTICS => {}
        Some(WireJson::Str(other)) => {
            return Err(IrError::unsupported(
                "unsupported_mapping_semantics",
                format!(
                    "unsupported tla-mapping semantics `{other}` (expected `{RESPONSE_SEMANTICS}`)"
                ),
            ));
        }
        None => {
            return Err(IrError::unsupported(
                "unsupported_mapping_semantics",
                format!("missing tla-mapping `semantics` (expected `{RESPONSE_SEMANTICS}`)"),
            ));
        }
        Some(_) => {
            return Err(IrError::invalid(
                "invalid_mapping",
                "tla-mapping field `semantics` must be a string",
            ));
        }
    }

    for k in obj.keys() {
        if !ALLOWED_KEYS.contains(&k.as_str()) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("unknown field `{k}` in tla-mapping"),
            ));
        }
    }

    let get_nonempty_str = |key: &str| -> IrResult<String> {
        let s = req_field(obj, key, "tla-mapping")?.as_str(&format!("tla-mapping.{key}"))?;
        if s.is_empty() {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("tla-mapping field `{key}` must be nonempty"),
            ));
        }
        Ok(s.to_owned())
    };

    let module = get_nonempty_str("module")?;
    if !is_valid_tla_module_name(&module) {
        return Err(IrError::invalid(
            "invalid_mapping",
            format!("invalid tla-mapping module name `{module}`"),
        ));
    }
    let law_module = get_nonempty_str("law_module")?;
    if !is_valid_upper_ident(&law_module) {
        return Err(IrError::invalid(
            "invalid_mapping",
            format!("invalid tla-mapping law_module `{law_module}`"),
        ));
    }
    let snapshot = get_nonempty_str("snapshot")?;
    if !is_valid_lower_ident(&snapshot) {
        return Err(IrError::invalid(
            "invalid_mapping",
            format!("invalid tla-mapping snapshot `{snapshot}`"),
        ));
    }
    let subject = get_nonempty_str("subject")?;
    if !is_valid_lower_ident(&subject) {
        return Err(IrError::invalid(
            "invalid_mapping",
            format!("invalid tla-mapping subject `{subject}`"),
        ));
    }
    let source_handle = match obj.get("source_handle") {
        None | Some(WireJson::Null) => None,
        Some(v) => {
            let s = v.as_str("tla-mapping.source_handle")?;
            HandleRef::parse(s).map_err(|_| {
                IrError::invalid(
                    "invalid_mapping",
                    format!("invalid tla-mapping source_handle `{s}`"),
                )
            })?;
            Some(s.to_owned())
        }
    };
    let entity = get_nonempty_str("entity")?;
    if !is_valid_entity_qname(&entity) {
        return Err(IrError::invalid(
            "invalid_mapping",
            format!("invalid tla-mapping entity `{entity}`"),
        ));
    }
    let correspondence_kind = get_nonempty_str("correspondence_kind")?;
    if !matches!(
        correspondence_kind.as_str(),
        "finite_model_bounded" | "exact_finite_domain"
    ) {
        return Err(IrError::invalid(
            "invalid_mapping",
            format!("invalid tla-mapping correspondence_kind `{correspondence_kind}`"),
        ));
    }
    let source_origin_mode = get_nonempty_str("source_origin_mode")?;
    if !matches!(
        source_origin_mode.as_str(),
        "observed" | "proposed" | "specification"
    ) {
        return Err(IrError::invalid(
            "invalid_mapping",
            format!("invalid tla-mapping source_origin_mode `{source_origin_mode}`"),
        ));
    }
    let _check_deadlock =
        req_field(obj, "check_deadlock", "tla-mapping")?.as_bool("tla-mapping.check_deadlock")?;

    validate_digests(req_field(obj, "digests", "tla-mapping")?)?;
    let (variables, bounded_state_vars) =
        parse_variables(req_field(obj, "variables", "tla-mapping")?)?;
    validate_actions(req_field(obj, "actions", "tla-mapping")?)?;
    let inv_to_law = parse_invariants(req_field(obj, "invariants", "tla-mapping")?)?;

    let excl_arr = req_field(obj, "excluded_optional_invariants", "tla-mapping")?
        .as_arr("tla-mapping.excluded_optional_invariants")?;
    for item in excl_arr {
        let _ = item.as_str("tla-mapping.excluded_optional_invariants[]")?;
    }

    let assump_arr =
        req_field(obj, "assumptions", "tla-mapping")?.as_arr("tla-mapping.assumptions")?;
    let mut assumptions = Vec::with_capacity(assump_arr.len());
    let mut bounded_param_vars: u64 = 0;
    for item in assump_arr {
        let s = item.as_str("tla-mapping.assumptions[]")?;
        if s.starts_with("param_domain:") {
            bounded_param_vars += 1;
        }
        assumptions.push(s.to_owned());
    }

    let bounded_variable_count = req_field(obj, "bounded_variable_count", "tla-mapping")?
        .as_u64("tla-mapping.bounded_variable_count")?;
    let expected_bounded = bounded_state_vars + bounded_param_vars;
    if bounded_variable_count != expected_bounded {
        return Err(IrError::invalid(
            "invalid_mapping",
            format!(
                "inconsistent tla-mapping bounded_variable_count ({bounded_variable_count} != state {bounded_state_vars} + param {bounded_param_vars})"
            ),
        ));
    }
    if (correspondence_kind == "exact_finite_domain" && bounded_variable_count > 0)
        || (correspondence_kind == "finite_model_bounded" && bounded_variable_count == 0)
    {
        return Err(IrError::invalid(
            "invalid_mapping",
            format!(
                "correspondence_kind `{correspondence_kind}` conflicts with bounded_variable_count {bounded_variable_count}"
            ),
        ));
    }

    Ok(ParsedMapping {
        module,
        law_module,
        snapshot,
        subject,
        source_handle,
        entity,
        source_origin_mode,
        correspondence_kind,
        bounded_variable_count,
        variables,
        inv_to_law,
        assumptions,
    })
}

fn validate_digests(v: &WireJson) -> IrResult<()> {
    let map = v.as_obj("tla-mapping.digests")?;
    for k in map.keys() {
        if !REQ_DIGESTS.contains(&k.as_str()) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("unknown key `{k}` in tla-mapping.digests"),
            ));
        }
    }
    for req_k in REQ_DIGESTS {
        let raw = req_field(map, req_k, "tla-mapping.digests")?
            .as_str(&format!("tla-mapping.digests.{req_k}"))?;
        let valid = raw.len() == 71
            && raw.starts_with("sha256:")
            && raw.as_bytes()[7..]
                .iter()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
        if !valid {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("tla-mapping.digests.{req_k} must be `sha256:<64hex>`"),
            ));
        }
    }
    Ok(())
}

fn parse_variables(v: &WireJson) -> IrResult<(Vec<MappingVar>, u64)> {
    let arr = v.as_arr("tla-mapping.variables")?;
    if arr.is_empty() {
        return Err(IrError::invalid(
            "invalid_mapping",
            "tla-mapping `variables` array must not be empty",
        ));
    }
    let mut vars = Vec::with_capacity(arr.len());
    let mut seen_fields = BTreeSet::new();
    let mut seen_short = BTreeSet::new();
    let mut seen_tla = BTreeSet::new();
    let mut bounded_state = 0u64;
    for item in arr {
        let obj = item.as_obj("tla-mapping.variables[]")?;
        let req_s = |k: &str| -> IrResult<String> {
            let s = req_field(obj, k, "tla-mapping.variables[]")?.as_str(k)?;
            if s.is_empty() {
                return Err(IrError::invalid(
                    "invalid_mapping",
                    format!("tla-mapping.variables[].{k} must be nonempty"),
                ));
            }
            Ok(s.to_owned())
        };
        let archsig_field = req_s("archsig_field")?;
        if !is_valid_field_qname(&archsig_field) || !seen_fields.insert(archsig_field.clone()) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("invalid or duplicate archsig_field `{archsig_field}`"),
            ));
        }
        let short_field = req_s("short_field")?;
        if !archsig_lang::lexer::is_valid_field_key(&short_field)
            || !seen_short.insert(short_field.clone())
        {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("invalid or duplicate short_field `{short_field}`"),
            ));
        }
        let tla_var = req_s("tla_var")?;
        if !tla_var
            .bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic())
            || !tla_var
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || !seen_tla.insert(tla_var.clone())
        {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("invalid or duplicate tla_var `{tla_var}`"),
            ));
        }
        let ty = req_s("type")?;
        let _init_tla = req_s("init_tla")?;
        let bound_opt = obj.get("bound").filter(|b| !matches!(b, WireJson::Null));
        let mut variants = Vec::new();
        match ty.as_str() {
            "Z" => {
                let Some(bv) = bound_opt else {
                    return Err(IrError::invalid(
                        "invalid_mapping",
                        format!("Z variable `{archsig_field}` must include explicit `bound`"),
                    ));
                };
                validate_bound_obj(bv, &archsig_field)?;
                bounded_state += 1;
            }
            "Bool" => {
                if bound_opt.is_some() {
                    return Err(IrError::invalid(
                        "invalid_mapping",
                        format!("Bool variable `{archsig_field}` must not specify `bound`"),
                    ));
                }
            }
            _other if is_valid_type_ref(&ty) => {
                if bound_opt.is_some() {
                    return Err(IrError::invalid(
                        "invalid_mapping",
                        format!(
                            "finite enum variable `{archsig_field}` must not specify `bound`"
                        ),
                    ));
                }
                let Some(WireJson::Arr(vlist)) = obj.get("variants") else {
                    return Err(IrError::invalid(
                        "invalid_mapping",
                        format!(
                            "finite enum variable `{archsig_field}` (`{ty}`) must specify non-empty `variants`"
                        ),
                    ));
                };
                for vv in vlist {
                    let s = vv.as_str("tla-mapping.variables[].variants[]")?;
                    if !is_valid_upper_ident(s) {
                        return Err(IrError::invalid(
                            "invalid_mapping",
                            format!("invalid enum variant `{s}` for `{archsig_field}`"),
                        ));
                    }
                    variants.push(s.to_owned());
                }
                if variants.is_empty() {
                    return Err(IrError::invalid(
                        "invalid_mapping",
                        format!("finite enum `variants` must not be empty for `{archsig_field}`"),
                    ));
                }
            }
            other => {
                return Err(IrError::invalid(
                    "invalid_mapping",
                    format!("unsupported variable type `{other}` in tla-mapping"),
                ));
            }
        }
        vars.push(MappingVar {
            archsig_field,
            short_field,
            tla_var,
            ty,
            variants,
        });
    }
    Ok((vars, bounded_state))
}

fn validate_bound_obj(v: &WireJson, field: &str) -> IrResult<()> {
    let map = v.as_obj("tla-mapping.variables[].bound")?;
    let parse_num = |k: &str| -> IrResult<i64> {
        let s = req_field(map, k, "bound")?.as_str(k)?;
        s.parse::<i64>().map_err(|_| {
            IrError::invalid(
                "invalid_mapping",
                format!("invalid bound.{k} `{s}` for `{field}`"),
            )
        })
    };
    let min = parse_num("min")?;
    let max = parse_num("max")?;
    if min > max {
        return Err(IrError::invalid(
            "invalid_mapping",
            format!("invalid bound for `{field}`: min ({min}) > max ({max})"),
        ));
    }
    Ok(())
}

fn validate_actions(v: &WireJson) -> IrResult<()> {
    let arr = v.as_arr("tla-mapping.actions")?;
    if arr.is_empty() {
        return Err(IrError::invalid(
            "invalid_mapping",
            "tla-mapping `actions` array must not be empty",
        ));
    }
    for item in arr {
        let obj = item.as_obj("tla-mapping.actions[]")?;
        let op = req_field(obj, "archsig_operation", "tla-mapping.actions[]")?
            .as_str("archsig_operation")?;
        let short = req_field(obj, "short_name", "tla-mapping.actions[]")?.as_str("short_name")?;
        let act = req_field(obj, "tla_action", "tla-mapping.actions[]")?.as_str("tla_action")?;
        if !is_valid_member_qname(op) || !is_valid_lower_ident(short) || act.is_empty() {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("invalid tla-mapping.actions[] entry `{op}`"),
            ));
        }
    }
    Ok(())
}

fn parse_invariants(v: &WireJson) -> IrResult<BTreeMap<String, String>> {
    let arr = v.as_arr("tla-mapping.invariants")?;
    let mut inv_to_law = BTreeMap::new();
    for item in arr {
        let obj = item.as_obj("tla-mapping.invariants[]")?;
        let inv =
            req_field(obj, "tla_invariant", "tla-mapping.invariants[]")?.as_str("tla_invariant")?;
        let arch_inv = req_field(obj, "archsig_invariant", "tla-mapping.invariants[]")?
            .as_str("archsig_invariant")?;
        let short =
            req_field(obj, "short_name", "tla-mapping.invariants[]")?.as_str("short_name")?;
        if inv.is_empty() || !is_valid_member_qname(arch_inv) || !is_valid_lower_ident(short) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("invalid tla-mapping.invariants[] entry `{arch_inv}`"),
            ));
        }
        if inv_to_law
            .insert(inv.to_owned(), arch_inv.to_owned())
            .is_some()
        {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("duplicate tla_invariant `{inv}` in tla-mapping.invariants[]"),
            ));
        }
    }
    Ok(inv_to_law)
}
