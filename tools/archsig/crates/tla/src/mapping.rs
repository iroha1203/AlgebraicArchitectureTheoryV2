//! `archsig.tla-mapping/1` JSON の厳格パース・バージョン先行判定・不変条件検証。

use crate::TLA_MAPPING_FORMAT;
use crate::ident::{
    is_valid_entity_qname, is_valid_field_qname, is_valid_lower_ident, is_valid_member_qname,
    is_valid_tla_module_name, is_valid_type_ref, is_valid_upper_ident,
};
use crate::render::{FairnessMode, IntBound, SubjectExportMeta};
use archsig_ir::json_wire::{parse_wire_json, req_field};
use archsig_ir::store::HandleRef;
use archsig_ir::{IrError, IrResult, RESPONSE_SEMANTICS, WireJson, WireJsonExt};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MappingVar {
    pub subject: String,
    pub archsig_field: String,
    pub short_field: String,
    pub tla_var: String,
    pub ty: String,
    pub variants: Vec<String>,
    pub bound: Option<IntBound>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MappingDigests {
    pub law_model_digest: String,
    pub archmap_model_digest: String,
    pub tla_bytes_digest: String,
    pub cfg_bytes_digest: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedMapping {
    pub module: String,
    pub law_module: String,
    pub snapshot: String,
    pub subject: String,
    pub subjects: Vec<SubjectExportMeta>,
    pub source_handle: Option<String>,
    pub entity: String,
    pub source_origin_mode: String,
    pub correspondence_kind: String,
    pub bounded_variable_count: u64,
    pub check_deadlock: bool,
    pub fairness: Option<FairnessMode>,
    pub digests: MappingDigests,
    pub variables: Vec<MappingVar>,
    pub action_to_op: BTreeMap<String, String>,
    pub inv_to_law: BTreeMap<String, String>,
    pub prop_to_view: BTreeMap<String, String>,
    pub state_constraints: Vec<String>,
    pub selected_ops: Vec<String>,
    pub param_bounds: BTreeMap<String, IntBound>,
    pub assumptions: Vec<String>,
}

const ALLOWED_KEYS: &[&str] = &[
    "format",
    "semantics",
    "module",
    "law_module",
    "snapshot",
    "subject",
    "subjects",
    "source_handle",
    "entity",
    "source_origin_mode",
    "correspondence_kind",
    "bounded_variable_count",
    "check_deadlock",
    "fairness",
    "digests",
    "variables",
    "actions",
    "invariants",
    "state_constraints",
    "properties",
    "selected_ops",
    "param_bounds",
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
    let subjects = parse_subjects_opt(obj.get("subjects"), &subject, &entity)?;
    let multi_subject = subjects.len() > 1;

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
    let check_deadlock =
        req_field(obj, "check_deadlock", "tla-mapping")?.as_bool("tla-mapping.check_deadlock")?;
    let fairness = match obj.get("fairness") {
        None | Some(WireJson::Null) => None,
        Some(v) => {
            let s = v.as_str("tla-mapping.fairness")?;
            let parsed = FairnessMode::parse_str(s).ok_or_else(|| {
                IrError::invalid(
                    "invalid_mapping",
                    format!("invalid tla-mapping fairness `{s}` (expected none|weak|strong)"),
                )
            })?;
            Some(parsed)
        }
    };

    let digests = validate_digests(req_field(obj, "digests", "tla-mapping")?)?;
    let valid_subject_ids: BTreeSet<&str> = subjects.iter().map(|s| s.subject.as_str()).collect();
    let (variables, bounded_state_vars) = parse_variables(
        req_field(obj, "variables", "tla-mapping")?,
        &subject,
        multi_subject,
        &valid_subject_ids,
    )?;
    for sm in &subjects {
        if !variables.iter().any(|v| v.subject == sm.subject) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!(
                    "tla-mapping subject `{}` has no declared state variables",
                    sm.subject
                ),
            ));
        }
    }
    let action_to_op = parse_actions(req_field(obj, "actions", "tla-mapping")?)?;
    let inv_to_law = parse_invariants(req_field(obj, "invariants", "tla-mapping")?)?;
    let state_constraints = parse_state_constraints_opt(obj.get("state_constraints"))?;
    let prop_to_view = parse_properties_opt(obj.get("properties"))?;
    if fairness.is_some() && prop_to_view.is_empty() {
        return Err(IrError::invalid(
            "invalid_mapping",
            "tla-mapping declares `fairness` without any temporal `properties`",
        ));
    }
    let selected_ops = parse_selected_ops_opt(obj.get("selected_ops"))?;

    let excl_arr = req_field(obj, "excluded_optional_invariants", "tla-mapping")?
        .as_arr("tla-mapping.excluded_optional_invariants")?;
    for item in excl_arr {
        let _ = item.as_str("tla-mapping.excluded_optional_invariants[]")?;
    }

    let assump_arr =
        req_field(obj, "assumptions", "tla-mapping")?.as_arr("tla-mapping.assumptions")?;
    let mut assumptions = Vec::with_capacity(assump_arr.len());
    let mut bounded_param_vars: u64 = 0;
    let mut param_bounds_from_assumptions = BTreeMap::new();
    for item in assump_arr {
        let s = item.as_str("tla-mapping.assumptions[]")?;
        if let Some(rest) = s.strip_prefix("param_domain:") {
            bounded_param_vars += 1;
            let Some((raw_k, raw_rng)) = rest.split_once(" in ") else {
                return Err(IrError::invalid(
                    "invalid_mapping",
                    format!("malformed tla-mapping param_domain assumption `{s}`"),
                ));
            };
            let k = raw_k.trim();
            if !is_valid_param_bound_key(k) {
                return Err(IrError::invalid(
                    "invalid_mapping",
                    format!("invalid param_domain key `{k}` in tla-mapping.assumptions[]"),
                ));
            }
            let Some((lo_s, hi_s)) = raw_rng.split_once("..") else {
                return Err(IrError::invalid(
                    "invalid_mapping",
                    format!("malformed param_domain range in `{s}`"),
                ));
            };
            let (Ok(min), Ok(max)) = (lo_s.trim().parse::<i64>(), hi_s.trim().parse::<i64>())
            else {
                return Err(IrError::invalid(
                    "invalid_mapping",
                    format!("invalid param_domain integer bounds in `{s}`"),
                ));
            };
            if min > max {
                return Err(IrError::invalid(
                    "invalid_mapping",
                    format!("invalid param_domain range `{min}..{max}` in `{s}`"),
                ));
            }
            if param_bounds_from_assumptions
                .insert(k.to_owned(), IntBound { min, max })
                .is_some()
            {
                return Err(IrError::invalid(
                    "invalid_mapping",
                    format!("duplicate param_domain assumption for `{k}`"),
                ));
            }
        }
        assumptions.push(s.to_owned());
    }
    let param_bounds = match obj.get("param_bounds") {
        None | Some(WireJson::Null) => param_bounds_from_assumptions,
        Some(v) => {
            let parsed_pb = parse_param_bounds_obj(v)?;
            if parsed_pb != param_bounds_from_assumptions {
                return Err(IrError::invalid(
                    "invalid_mapping",
                    "inconsistent tla-mapping `param_bounds` vs `param_domain:` assumptions",
                ));
            }
            parsed_pb
        }
    };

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
        subjects,
        source_handle,
        entity,
        source_origin_mode,
        correspondence_kind,
        bounded_variable_count,
        check_deadlock,
        fairness,
        digests,
        variables,
        action_to_op,
        inv_to_law,
        prop_to_view,
        state_constraints,
        selected_ops,
        param_bounds,
        assumptions,
    })
}

fn parse_subjects_opt(
    v: Option<&WireJson>,
    primary_subject: &str,
    primary_entity: &str,
) -> IrResult<Vec<SubjectExportMeta>> {
    let Some(val) = v.filter(|x| !matches!(x, WireJson::Null)) else {
        return Ok(vec![SubjectExportMeta {
            subject: primary_subject.to_owned(),
            entity: primary_entity.to_owned(),
        }]);
    };
    let arr = val.as_arr("tla-mapping.subjects")?;
    if arr.is_empty() {
        return Err(IrError::invalid(
            "invalid_mapping",
            "tla-mapping `subjects` array must not be empty",
        ));
    }
    let mut out = Vec::with_capacity(arr.len());
    let mut seen = BTreeSet::new();
    for item in arr {
        let obj = item.as_obj("tla-mapping.subjects[]")?;
        let s = req_field(obj, "subject", "tla-mapping.subjects[]")?.as_str("subject")?;
        let e = req_field(obj, "entity", "tla-mapping.subjects[]")?.as_str("entity")?;
        if !is_valid_lower_ident(s) || !seen.insert(s.to_owned()) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("invalid or duplicate subject `{s}` in tla-mapping.subjects[]"),
            ));
        }
        if !is_valid_entity_qname(e) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("invalid entity `{e}` in tla-mapping.subjects[]"),
            ));
        }
        out.push(SubjectExportMeta {
            subject: s.to_owned(),
            entity: e.to_owned(),
        });
    }
    if out[0].subject != primary_subject || out[0].entity != primary_entity {
        return Err(IrError::invalid(
            "invalid_mapping",
            format!(
                "tla-mapping.subjects[0] (`{}`: `{}`) does not match primary subject/entity (`{primary_subject}`: `{primary_entity}`)",
                out[0].subject, out[0].entity
            ),
        ));
    }
    Ok(out)
}

fn validate_digests(v: &WireJson) -> IrResult<MappingDigests> {
    let map = v.as_obj("tla-mapping.digests")?;
    for k in map.keys() {
        if !REQ_DIGESTS.contains(&k.as_str()) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("unknown key `{k}` in tla-mapping.digests"),
            ));
        }
    }
    let mut parsed = BTreeMap::new();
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
        parsed.insert(*req_k, raw.to_owned());
    }
    Ok(MappingDigests {
        law_model_digest: parsed.remove("law_model_digest").unwrap_or_default(),
        archmap_model_digest: parsed.remove("archmap_model_digest").unwrap_or_default(),
        tla_bytes_digest: parsed.remove("tla_bytes_digest").unwrap_or_default(),
        cfg_bytes_digest: parsed.remove("cfg_bytes_digest").unwrap_or_default(),
    })
}

fn parse_variables(
    v: &WireJson,
    default_subject: &str,
    multi_subject: bool,
    valid_subjects: &BTreeSet<&str>,
) -> IrResult<(Vec<MappingVar>, u64)> {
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
        let var_subject = match obj.get("subject") {
            Some(WireJson::Str(s)) if !s.is_empty() => {
                if !is_valid_lower_ident(s) || !valid_subjects.contains(s.as_str()) {
                    return Err(IrError::invalid(
                        "invalid_mapping",
                        format!("invalid or unknown variable subject `{s}` in tla-mapping"),
                    ));
                }
                s.clone()
            }
            Some(_) => {
                return Err(IrError::invalid(
                    "invalid_mapping",
                    "tla-mapping.variables[].subject must be a non-empty string",
                ));
            }
            None => {
                if multi_subject {
                    return Err(IrError::invalid(
                        "invalid_mapping",
                        "multi-subject tla-mapping requires `subject` on every variable entry",
                    ));
                }
                default_subject.to_owned()
            }
        };
        let archsig_field = req_s("archsig_field")?;
        if !is_valid_field_qname(&archsig_field)
            || !seen_fields.insert((var_subject.clone(), archsig_field.clone()))
        {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("invalid or duplicate archsig_field `{archsig_field}`"),
            ));
        }
        let short_field = req_s("short_field")?;
        if !archsig_lang::lexer::is_valid_field_key(&short_field)
            || !seen_short.insert((var_subject.clone(), short_field.clone()))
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
        let inner_ty = ty
            .strip_prefix("Option<")
            .and_then(|s| s.strip_suffix('>'))
            .unwrap_or(ty.as_str());
        if ty.starts_with("Option<") && (inner_ty.starts_with("Option<") || inner_ty.is_empty()) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("unsupported nested or malformed Option type `{ty}` in tla-mapping"),
            ));
        }
        let parsed_bound = match inner_ty {
            "Z" => {
                let Some(bv) = bound_opt else {
                    return Err(IrError::invalid(
                        "invalid_mapping",
                        format!("{ty} variable `{archsig_field}` must include explicit `bound`"),
                    ));
                };
                let b = validate_bound_obj(bv, &archsig_field)?;
                bounded_state += 1;
                Some(b)
            }
            "Bool" => {
                if bound_opt.is_some() {
                    return Err(IrError::invalid(
                        "invalid_mapping",
                        format!("{ty} variable `{archsig_field}` must not specify `bound`"),
                    ));
                }
                None
            }
            _other if is_valid_type_ref(inner_ty) => {
                if bound_opt.is_some() {
                    return Err(IrError::invalid(
                        "invalid_mapping",
                        format!("finite enum variable `{archsig_field}` must not specify `bound`"),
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
                None
            }
            other => {
                return Err(IrError::invalid(
                    "invalid_mapping",
                    format!("unsupported variable type `{other}` in tla-mapping"),
                ));
            }
        };
        vars.push(MappingVar {
            subject: var_subject,
            archsig_field,
            short_field,
            tla_var,
            ty,
            variants,
            bound: parsed_bound,
        });
    }
    Ok((vars, bounded_state))
}

fn validate_bound_obj(v: &WireJson, field: &str) -> IrResult<IntBound> {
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
    Ok(IntBound { min, max })
}

fn is_valid_param_bound_key(k: &str) -> bool {
    let Some((op_part, param_part)) = k.rsplit_once('.') else {
        return false;
    };
    is_valid_lower_ident(param_part)
        && (is_valid_lower_ident(op_part) || is_valid_member_qname(op_part))
}

fn parse_param_bounds_obj(v: &WireJson) -> IrResult<BTreeMap<String, IntBound>> {
    let map = v.as_obj("tla-mapping.param_bounds")?;
    let mut out = BTreeMap::new();
    for (k, bv) in map {
        if !is_valid_param_bound_key(k) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!(
                    "invalid tla-mapping.param_bounds key `{k}` (expected `<op>.<param>` or `<Law>.<op>.<param>`)"
                ),
            ));
        }
        let b = validate_bound_obj(bv, k)?;
        out.insert(k.clone(), b);
    }
    Ok(out)
}

fn parse_actions(v: &WireJson) -> IrResult<BTreeMap<String, String>> {
    let arr = v.as_arr("tla-mapping.actions")?;
    if arr.is_empty() {
        return Err(IrError::invalid(
            "invalid_mapping",
            "tla-mapping `actions` array must not be empty",
        ));
    }
    let mut action_to_op = BTreeMap::new();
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
        action_to_op.insert(act.to_owned(), op.to_owned());
    }
    Ok(action_to_op)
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

fn parse_state_constraints_opt(v: Option<&WireJson>) -> IrResult<Vec<String>> {
    let Some(val) = v.filter(|x| !matches!(x, WireJson::Null)) else {
        return Ok(Vec::new());
    };
    let arr = val.as_arr("tla-mapping.state_constraints")?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let obj = item.as_obj("tla-mapping.state_constraints[]")?;
        let view = req_field(obj, "archsig_view", "tla-mapping.state_constraints[]")?
            .as_str("archsig_view")?;
        let short = req_field(obj, "short_name", "tla-mapping.state_constraints[]")?
            .as_str("short_name")?;
        let tla_c = req_field(obj, "tla_constraint", "tla-mapping.state_constraints[]")?
            .as_str("tla_constraint")?;
        if tla_c.is_empty() || !is_valid_member_qname(view) || !is_valid_lower_ident(short) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("invalid tla-mapping.state_constraints[] entry `{view}`"),
            ));
        }
        out.push(view.to_owned());
    }
    Ok(out)
}

fn parse_properties_opt(v: Option<&WireJson>) -> IrResult<BTreeMap<String, String>> {
    let Some(val) = v.filter(|x| !matches!(x, WireJson::Null)) else {
        return Ok(BTreeMap::new());
    };
    let arr = val.as_arr("tla-mapping.properties")?;
    let mut out = BTreeMap::new();
    for item in arr {
        let obj = item.as_obj("tla-mapping.properties[]")?;
        let view =
            req_field(obj, "archsig_view", "tla-mapping.properties[]")?.as_str("archsig_view")?;
        let short =
            req_field(obj, "short_name", "tla-mapping.properties[]")?.as_str("short_name")?;
        let tla_p =
            req_field(obj, "tla_property", "tla-mapping.properties[]")?.as_str("tla_property")?;
        if tla_p.is_empty() || !is_valid_member_qname(view) || !is_valid_lower_ident(short) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("invalid tla-mapping.properties[] entry `{view}`"),
            ));
        }
        if out.insert(tla_p.to_owned(), view.to_owned()).is_some() {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("duplicate tla_property `{tla_p}` in tla-mapping.properties[]"),
            ));
        }
    }
    Ok(out)
}

fn parse_selected_ops_opt(v: Option<&WireJson>) -> IrResult<Vec<String>> {
    let Some(val) = v.filter(|x| !matches!(x, WireJson::Null)) else {
        return Ok(Vec::new());
    };
    let arr = val.as_arr("tla-mapping.selected_ops")?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let s = item.as_str("tla-mapping.selected_ops[]")?;
        if !(is_valid_lower_ident(s) || is_valid_member_qname(s)) {
            return Err(IrError::invalid(
                "invalid_mapping",
                format!("invalid tla-mapping.selected_ops[] entry `{s}`"),
            ));
        }
        out.push(s.to_owned());
    }
    Ok(out)
}

const TLA_MAPPING_DIGEST_PREFIX: &str = "\\* archsig_mapping_digest: ";

/// `tla-mapping.json` の `digests` 以外の全メタデータ（variables/bound/assumptions/check_deadlock/subject 等）の正規化 SHA-256 を計算する。
pub fn compute_mapping_metadata_digest_from_wire(wire: &WireJson) -> IrResult<String> {
    let obj = wire.as_obj("tla-mapping")?;
    let mut filtered = BTreeMap::new();
    for (k, v) in obj {
        if k == "digests" {
            continue;
        }
        filtered.insert(k.clone(), v.clone());
    }
    let line = WireJson::Obj(filtered.into()).try_to_canonical_json_line()?;
    Ok(archsig_common::canonical::sha256_digest(line.as_bytes()))
}

/// 生成した `.tla` モジュールの 1 行目（`---- MODULE ... ----`）直後に `archsig_mapping_digest` コメントを埋め込む。
pub fn embed_mapping_digest_in_tla(tla_text: &str, digest: &str) -> String {
    let tag = format!("{TLA_MAPPING_DIGEST_PREFIX}{digest}\n");
    if let Some(nl) = tla_text.find('\n') {
        let mut out = String::with_capacity(tla_text.len() + tag.len());
        out.push_str(&tla_text[..=nl]);
        out.push_str(&tag);
        out.push_str(&tla_text[nl + 1..]);
        out
    } else {
        format!("{tla_text}\n{tag}")
    }
}

/// `.tla` モジュールヘッダから `\* archsig_mapping_digest: sha256:...` を抽出する。
pub fn extract_mapping_digest_from_tla(tla_text: &str) -> Option<String> {
    for line in tla_text.lines().take(16) {
        if let Some(rest) = line.trim().strip_prefix(TLA_MAPPING_DIGEST_PREFIX) {
            let trimmed = rest.trim();
            if !trimmed.is_empty() {
                return Some(trimmed.to_owned());
            }
        }
    }
    None
}
