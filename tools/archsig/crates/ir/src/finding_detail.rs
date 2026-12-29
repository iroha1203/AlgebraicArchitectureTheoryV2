//! `findings[].detail` の `code` 別スキーマ構築ビルダーと実行時検証（`results.md §2.3`）。

use crate::codes::UndeterminedCode;
use crate::envelope::Finding;
use crate::error::{IrError, IrResult};
use crate::finding_codes::{DomainFindingCode, FindingCode};
use crate::json_wire::{WireJson, WireJsonExt, WireJsonObject};
use std::collections::BTreeMap;

/// 26 種 `UndeterminedCode` 用の統一 `detail` を構築する（必須: `code`, `detail`）。
pub fn undetermined_detail(code: UndeterminedCode, detail: impl Into<String>) -> WireJson {
    undetermined_detail_with_extras(code, detail, &[])
}

/// 26 種 `UndeterminedCode` 用の統一 `detail` をコンテキスト付随キー付きで構築する。
pub fn undetermined_detail_with_extras(
    code: UndeterminedCode,
    detail: impl Into<String>,
    extras: &[(&str, WireJson)],
) -> WireJson {
    let mut map = WireJsonObject::new();
    for (k, v) in extras {
        map.insert((*k).to_owned(), v.clone());
    }
    map.insert("code".to_owned(), WireJson::Str(code.as_str().to_owned()));
    map.insert("detail".to_owned(), WireJson::Str(detail.into()));
    WireJson::Obj(map)
}

/// `unobserved_dependency` 用の統一 `detail`（必須: `code`, `detail`, `missing_slots: Arr<Str>`）。
pub fn unobserved_dependency_detail(
    detail: impl Into<String>,
    missing_slots: Vec<String>,
    extras: &[(&str, WireJson)],
) -> WireJson {
    let mut map = WireJsonObject::new();
    for (k, v) in extras {
        map.insert((*k).to_owned(), v.clone());
    }
    map.insert(
        "code".to_owned(),
        WireJson::Str(UndeterminedCode::UnobservedDependency.as_str().to_owned()),
    );
    map.insert("detail".to_owned(), WireJson::Str(detail.into()));
    map.insert(
        "missing_slots".to_owned(),
        WireJson::Arr(missing_slots.into_iter().map(WireJson::Str).collect()),
    );
    WireJson::Obj(map)
}

/// `guarded_operation_requires_model_check` 用の統一 `detail`（必須: `code`, `detail`, `guarded_operations`）。
pub fn guarded_ops_detail(
    detail: impl Into<String>,
    guarded_operations: Vec<String>,
    snapshot: Option<&str>,
) -> WireJson {
    let mut map = WireJsonObject::new();
    map.insert(
        "code".to_owned(),
        WireJson::Str(
            UndeterminedCode::GuardedOperationRequiresModelCheck
                .as_str()
                .to_owned(),
        ),
    );
    map.insert("detail".to_owned(), WireJson::Str(detail.into()));
    map.insert(
        "guarded_operations".to_owned(),
        WireJson::Arr(guarded_operations.into_iter().map(WireJson::Str).collect()),
    );
    if let Some(snap) = snapshot {
        map.insert("snapshot".to_owned(), WireJson::Str(snap.to_owned()));
    }
    WireJson::Obj(map)
}

/// `invariant_violated` 用統一 `detail`。
pub fn invariant_violated_detail(
    invariant: impl Into<String>,
    bindings: &BTreeMap<String, String>,
    detail: impl Into<String>,
) -> WireJson {
    let mut bmap = WireJsonObject::new();
    for (k, v) in bindings {
        bmap.insert(k.clone(), WireJson::Str(v.clone()));
    }
    WireJson::obj([
        ("invariant", WireJson::Str(invariant.into())),
        ("target_kind", WireJson::Str("invariant".to_owned())),
        ("bindings", WireJson::Obj(bmap)),
        ("detail", WireJson::Str(detail.into())),
    ])
}

/// `invariant_violated` 用統一 `detail`（複数違反列挙時の違反連番・総数・打ち切りフラグ付き、P-14）。
pub fn invariant_violated_detail_with_counts(
    invariant: impl Into<String>,
    bindings: &BTreeMap<String, String>,
    detail: impl Into<String>,
    violation_index: usize,
    total_violations: usize,
    truncated: bool,
) -> WireJson {
    let mut bmap = WireJsonObject::new();
    for (k, v) in bindings {
        bmap.insert(k.clone(), WireJson::Str(v.clone()));
    }
    WireJson::obj([
        ("invariant", WireJson::Str(invariant.into())),
        ("target_kind", WireJson::Str("invariant".to_owned())),
        ("bindings", WireJson::Obj(bmap)),
        ("detail", WireJson::Str(detail.into())),
        ("violation_index", WireJson::Nat(violation_index as u64)),
        ("total_violations", WireJson::Nat(total_violations as u64)),
        ("truncated", WireJson::Bool(truncated)),
    ])
}

/// 複合診断コード（`closed_scope_repair_impossible` / `revision_refuted` /
/// `interpretation_robustness_refuted`）用の単一形状統一 `detail`（P-4）。
pub fn composite_certificate_detail(
    detail: impl Into<String>,
    certificate: Option<WireJson>,
) -> WireJson {
    WireJson::obj([
        ("detail", WireJson::Str(detail.into())),
        ("certificate", certificate.unwrap_or(WireJson::Null)),
    ])
}

/// `protocol_direct_switch_rejected` 用の単一形状統一 `detail`（P-4）。
pub fn protocol_direct_switch_detail(
    rejected: bool,
    detail: impl Into<String>,
    outcome: Option<WireJson>,
) -> WireJson {
    WireJson::obj([
        ("rejected", WireJson::Bool(rejected)),
        ("detail", WireJson::Str(detail.into())),
        ("outcome", outcome.unwrap_or(WireJson::Null)),
    ])
}

/// `compare_reading_law_incompatibility` 用の単一形状統一 `detail`（P-4）。
pub fn compare_reading_law_incompatibility_detail(
    detail: impl Into<String>,
    witness: WireJsonObject,
) -> WireJson {
    WireJson::obj([
        ("detail", WireJson::Str(detail.into())),
        ("witness", WireJson::Obj(witness)),
    ])
}

/// `partial_refuted` 用統一 `detail`。
pub fn partial_refuted_detail(invariant: impl Into<String>, detail: impl Into<String>) -> WireJson {
    WireJson::obj([
        ("invariant", WireJson::Str(invariant.into())),
        ("target_kind", WireJson::Str("invariant".to_owned())),
        ("detail", WireJson::Str(detail.into())),
    ])
}

/// `syzygy_lift_diagnosis` / `artin_detection_order` 用統一 `detail`（常に同構造）。
pub fn subset_certificate_detail(
    diagnosed_subset_len: usize,
    total_laws_len: usize,
    certificate: WireJson,
) -> WireJson {
    WireJson::obj([
        (
            "diagnosed_subset_len",
            WireJson::Nat(diagnosed_subset_len as u64),
        ),
        ("total_laws_len", WireJson::Nat(total_laws_len as u64)),
        ("certificate", certificate),
    ])
}

/// `show <handle>#<idx>` 用統一 `handle_candidate` `detail`（常に Object）。
pub fn handle_candidate_detail(
    index: usize,
    kind: &str,
    label: &str,
    cost: Option<&str>,
    payload: WireJson,
) -> WireJson {
    let mut map = WireJsonObject::new();
    map.insert("index".to_owned(), WireJson::Nat(index as u64));
    map.insert("kind".to_owned(), WireJson::Str(kind.to_owned()));
    map.insert("label".to_owned(), WireJson::Str(label.to_owned()));
    map.insert("payload".to_owned(), payload);
    if let Some(c) = cost {
        map.insert("cost".to_owned(), WireJson::Str(c.to_owned()));
    }
    WireJson::Obj(map)
}

/// アンカー鮮度・配置系（7 種）の統一 `detail`。
pub fn anchor_drift_detail(path: &str, range_label: &str, origin_id: Option<&str>) -> WireJson {
    let mut map = WireJsonObject::new();
    map.insert("path".to_owned(), WireJson::Str(path.to_owned()));
    map.insert(
        "range_label".to_owned(),
        WireJson::Str(range_label.to_owned()),
    );
    if let Some(oid) = origin_id {
        map.insert("origin_id".to_owned(), WireJson::Str(oid.to_owned()));
    }
    WireJson::Obj(map)
}

/// 単一 `"detail": Str` を持つ反証／競合系用統一ビルダー。
pub fn detail_text(detail: impl Into<String>) -> WireJson {
    WireJson::obj([("detail", WireJson::Str(detail.into()))])
}

/// `why-not` (`why_not_fix_violated` / `why_not_allow_out_of_scope` / `why_not_goal_violated` / `why_not_invariant_violated`) 用ビルダー。
pub fn why_not_fix_detail(
    fix_kind: &str,
    target: impl Into<String>,
    detail: impl Into<String>,
) -> WireJson {
    WireJson::obj([
        ("fix_kind", WireJson::Str(fix_kind.to_owned())),
        ("target", WireJson::Str(target.into())),
        ("detail", WireJson::Str(detail.into())),
    ])
}

pub fn why_not_allow_detail(
    reason: &str,
    subject: &str,
    field: &str,
    assigned: impl Into<String>,
    allowed_values: Option<Vec<String>>,
    detail: impl Into<String>,
) -> WireJson {
    why_not_allow_detail_with_pinned(
        reason,
        subject,
        field,
        assigned,
        allowed_values,
        &[],
        detail,
    )
}

pub fn why_not_allow_detail_with_pinned(
    reason: &str,
    subject: &str,
    field: &str,
    assigned: impl Into<String>,
    allowed_values: Option<Vec<String>>,
    pinned_unspecified_slots: &[String],
    detail: impl Into<String>,
) -> WireJson {
    let mut map = WireJsonObject::new();
    map.insert("reason".to_owned(), WireJson::Str(reason.to_owned()));
    map.insert("subject".to_owned(), WireJson::Str(subject.to_owned()));
    map.insert("field".to_owned(), WireJson::Str(field.to_owned()));
    map.insert("assigned".to_owned(), WireJson::Str(assigned.into()));
    map.insert("detail".to_owned(), WireJson::Str(detail.into()));
    if let Some(allowed) = allowed_values {
        map.insert(
            "allowed_values".to_owned(),
            WireJson::Arr(allowed.into_iter().map(WireJson::Str).collect()),
        );
    }
    if !pinned_unspecified_slots.is_empty() {
        map.insert(
            "pinned_unspecified_slots".to_owned(),
            WireJson::Arr(
                pinned_unspecified_slots
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        );
    }
    WireJson::Obj(map)
}

pub fn why_not_goal_detail(
    goal_kind: &str,
    expression: impl Into<String>,
    detail: impl Into<String>,
) -> WireJson {
    WireJson::obj([
        ("goal_kind", WireJson::Str(goal_kind.to_owned())),
        ("expression", WireJson::Str(expression.into())),
        ("detail", WireJson::Str(detail.into())),
    ])
}

pub fn why_not_invariant_detail(
    invariant: impl Into<String>,
    bindings: &BTreeMap<String, String>,
    detail: impl Into<String>,
) -> WireJson {
    let mut bmap = WireJsonObject::new();
    for (k, v) in bindings {
        bmap.insert(k.clone(), WireJson::Str(v.clone()));
    }
    WireJson::obj([
        ("invariant", WireJson::Str(invariant.into())),
        ("bindings", WireJson::Obj(bmap)),
        ("detail", WireJson::Str(detail.into())),
    ])
}

fn req_key<'a>(obj: &'a WireJsonObject, key: &str, code: &str) -> IrResult<&'a WireJson> {
    obj.get(key).ok_or_else(|| {
        IrError::invalid_envelope(format!("finding `{code}` detail missing key `{key}`"))
    })
}

fn req_str<'a>(obj: &'a WireJsonObject, key: &str, code: &str) -> IrResult<&'a str> {
    req_key(obj, key, code)?.as_str(&format!("Finding({code}).detail.{key}"))
}

fn req_bool(obj: &WireJsonObject, key: &str, code: &str) -> IrResult<()> {
    let _ = req_key(obj, key, code)?.as_bool(&format!("Finding({code}).detail.{key}"))?;
    Ok(())
}

fn req_nat(obj: &WireJsonObject, key: &str, code: &str) -> IrResult<()> {
    let _ = req_key(obj, key, code)?.as_u64(&format!("Finding({code}).detail.{key}"))?;
    Ok(())
}

fn req_obj(obj: &WireJsonObject, key: &str, code: &str) -> IrResult<()> {
    let _ = req_key(obj, key, code)?.as_obj(&format!("Finding({code}).detail.{key}"))?;
    Ok(())
}

fn req_arr(obj: &WireJsonObject, key: &str, code: &str) -> IrResult<()> {
    let _ = req_key(obj, key, code)?.as_arr(&format!("Finding({code}).detail.{key}"))?;
    Ok(())
}

fn req_str_arr(obj: &WireJsonObject, key: &str, code: &str) -> IrResult<()> {
    let items = req_key(obj, key, code)?.as_arr(&format!("Finding({code}).detail.{key}"))?;
    for (idx, item) in items.iter().enumerate() {
        let _ = item.as_str(&format!("Finding({code}).detail.{key}[{idx}]"))?;
    }
    Ok(())
}

fn opt_str_or_null(obj: &WireJsonObject, key: &str, code: &str) -> IrResult<()> {
    if let Some(v) = obj.get(key)
        && !matches!(v, WireJson::Null | WireJson::Str(_))
    {
        return Err(IrError::invalid_envelope(format!(
            "Finding({code}).detail.{key} must be string or null"
        )));
    }
    Ok(())
}

fn req_obj_or_null(obj: &WireJsonObject, key: &str, code: &str) -> IrResult<()> {
    let v = req_key(obj, key, code)?;
    if !matches!(v, WireJson::Null | WireJson::Obj(_)) {
        return Err(IrError::invalid_envelope(format!(
            "Finding({code}).detail.{key} must be object or null"
        )));
    }
    Ok(())
}

fn opt_nat(obj: &WireJsonObject, key: &str, code: &str) -> IrResult<()> {
    if let Some(v) = obj.get(key) {
        let _ = v.as_u64(&format!("Finding({code}).detail.{key}"))?;
    }
    Ok(())
}

fn opt_bool(obj: &WireJsonObject, key: &str, code: &str) -> IrResult<()> {
    if let Some(v) = obj.get(key) {
        let _ = v.as_bool(&format!("Finding({code}).detail.{key}"))?;
    }
    Ok(())
}

/// `CoeffDomain::wire()` / `PointDomain::wire()` 表現（文字列または `["Fp" | "Fp_points", "<p>"]` の 2 要素文字列配列）を検証する。
fn req_domain_wire(obj: &WireJsonObject, key: &str, code: &str) -> IrResult<()> {
    let v = req_key(obj, key, code)?;
    match v {
        WireJson::Str(_) => Ok(()),
        WireJson::Arr(items)
            if items.len() == 2
                && matches!((&items[0], &items[1]), (WireJson::Str(_), WireJson::Str(_))) =>
        {
            Ok(())
        }
        _ => Err(IrError::invalid_envelope(format!(
            "Finding({code}).detail.{key} must be domain string or [tag, modulus] string pair"
        ))),
    }
}

/// `Finding.detail` の `code` 別スキーマを実行時検証する（`results.md §2.3`・P-4/P-5 網羅検証）。
pub fn validate_finding_detail(finding: &Finding) -> IrResult<()> {
    let code = finding.code.as_str();
    let obj = finding.detail.as_obj(&format!("Finding({code}).detail"))?;
    if obj.is_empty() {
        return Err(IrError::invalid_envelope(format!(
            "finding `{code}` detail object must not be empty"
        )));
    }

    match finding.code {
        FindingCode::Undetermined(uc) => {
            let inner_code = req_str(obj, "code", code)?;
            if inner_code != uc.as_str() {
                return Err(IrError::invalid_envelope(format!(
                    "finding `{code}` detail.code `{inner_code}` mismatches finding.code `{code}`"
                )));
            }
            let _ = req_str(obj, "detail", code)?;
            match uc {
                UndeterminedCode::UnobservedDependency => req_str_arr(obj, "missing_slots", code)?,
                UndeterminedCode::GuardedOperationRequiresModelCheck => {
                    req_str_arr(obj, "guarded_operations", code)?
                }
                _ => {}
            }
            Ok(())
        }
        FindingCode::Domain(dc) => validate_domain_finding_detail(dc, code, obj),
    }
}

fn validate_domain_finding_detail(
    dc: DomainFindingCode,
    code: &str,
    obj: &WireJsonObject,
) -> IrResult<()> {
    match dc {
        DomainFindingCode::InvariantViolated => {
            req_str(obj, "invariant", code)?;
            req_str(obj, "target_kind", code)?;
            req_obj(obj, "bindings", code)?;
            req_str(obj, "detail", code)?;
            opt_nat(obj, "violation_index", code)?;
            opt_nat(obj, "total_violations", code)?;
            opt_bool(obj, "truncated", code)?;
        }
        DomainFindingCode::PartialRefuted => {
            req_str(obj, "invariant", code)?;
            req_str(obj, "target_kind", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::SafeSchemeCounterexampleWord => {
            req_str(obj, "subject", code)?;
            req_str_arr(obj, "word", code)?;
            opt_str_or_null(obj, "violating_law", code)?;
        }
        DomainFindingCode::SafeSchemeDualCounterexampleWord => {
            req_str(obj, "probe_id", code)?;
            req_str(obj, "subject", code)?;
            req_str_arr(obj, "word", code)?;
            opt_str_or_null(obj, "violating_law", code)?;
        }
        DomainFindingCode::SyzygyLiftDiagnosis | DomainFindingCode::ArtinDetectionOrder => {
            req_nat(obj, "diagnosed_subset_len", code)?;
            req_nat(obj, "total_laws_len", code)?;
            req_obj(obj, "certificate", code)?;
        }
        DomainFindingCode::RationalRelaxationComparison => {
            req_bool(obj, "solvable_over_q", code)?;
            req_str(obj, "particular", code)?;
            req_nat(obj, "kernel_dim", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::FarkasHalfspaceInfeasible => {
            req_arr(obj, "eq_multipliers", code)?;
            req_arr(obj, "ineq_multipliers", code)?;
            req_str(obj, "rhs_sum", code)?;
            req_str_arr(obj, "iis_constraints", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::InteractionAnalysis => {
            req_arr(obj, "minimal_failing_subsets", code)?;
            req_str_arr(obj, "parameters", code)?;
        }
        DomainFindingCode::IntegerPrimePowerUnsolvable => {
            req_str(obj, "task_name", code)?;
            req_bool(obj, "all_reeval_verified", code)?;
        }
        DomainFindingCode::HenselLocalObstruction => {
            req_str(obj, "kind", code)?;
            req_str(obj, "math_clause", code)?;
            req_nat(obj, "prime", code)?;
            req_nat(obj, "exponent", code)?;
            req_str(obj, "modulus", code)?;
            req_nat(obj, "nodes_explored", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::TowerLim1Obstruction => {
            req_str(obj, "kind", code)?;
            req_str(obj, "math_clause", code)?;
            req_nat(obj, "period", code)?;
            req_bool(obj, "finite_stages_solvable", code)?;
            req_bool(obj, "mittag_leffler_holds", code)?;
            req_nat(obj, "prime", code)?;
            req_nat(obj, "cech_torsion_order", code)?;
            req_str(obj, "residue_class", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::GuardedOpDomainConflict => {
            req_str(obj, "lhs_state", code)?;
            req_str(obj, "rhs_state", code)?;
            req_str(obj, "reason", code)?;
            req_str_arr(obj, "word", code)?;
            req_bool(obj, "lhs_defined", code)?;
            req_bool(obj, "rhs_defined", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::NormalizationSectionMissing => {
            req_nat(obj, "class_index", code)?;
            req_str_arr(obj, "candidate_states", code)?;
            req_str(obj, "op_name", code)?;
            req_str(obj, "detail", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::NormalizationInfoLoss => {
            req_nat(obj, "fiber_class_index", code)?;
            req_str(obj, "fixed_rep", code)?;
            req_nat(obj, "kernel_size", code)?;
            req_str(obj, "detail", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::SymmetryLiftH2Obstruction => {
            req_str(obj, "kind", code)?;
            req_str_arr(obj, "failing_pair", code)?;
            req_str_arr(obj, "failing_word", code)?;
            req_nat(obj, "vertical_group_order", code)?;
            req_bool(obj, "vertical_group_abelian", code)?;
            req_str(obj, "detail", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::ModularDomainExpansionLeak => {
            req_str(obj, "kind", code)?;
            req_str(obj, "target_domain", code)?;
            req_nat(obj, "intersection_growth_dim", code)?;
            req_nat(obj, "tor1_coker_dim", code)?;
            req_str_arr(obj, "leaked_witness_vectors", code)?;
            req_bool(obj, "value_map_descends", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::DerivedIntersectionTor1Nonzero => {
            req_str(obj, "math_clause", code)?;
            req_str_arr(obj, "vars", code)?;
            req_bool(obj, "common_solution_exists", code)?;
            req_nat(obj, "intersection_gb_len", code)?;
            req_nat(obj, "product_gb_len", code)?;
            req_str_arr(obj, "witness_polys", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::SpectralModeMismatch => {
            req_str(obj, "math_clause", code)?;
            req_str(obj, "coarse_char_poly", code)?;
            req_str(obj, "fine_char_poly", code)?;
            req_str(obj, "coarse_sqfree", code)?;
            req_str(obj, "fine_sqfree", code)?;
            req_bool(obj, "spectra_matched", code)?;
            req_bool(obj, "sqfree_matched", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::SpectralMonodromyObstruction => {
            req_str(obj, "math_clause", code)?;
            req_str(obj, "param_var", code)?;
            req_nat(obj, "total_degree_z", code)?;
            req_nat(obj, "separable_degree_z", code)?;
            req_str(obj, "discriminant", code)?;
            req_nat(obj, "global_section_count", code)?;
            req_bool(obj, "global_mode_selectable", code)?;
            req_bool(obj, "all_roots_split", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::FutureReqLiftObstructed => {
            req_str(obj, "id", code)?;
            req_bool(obj, "base_point_valid", code)?;
            req_nat(obj, "rank_jz", code)?;
            req_nat(obj, "torsor_dim", code)?;
            req_nat(obj, "coker_jz_dim", code)?;
            req_bool(obj, "smooth_chart_exists", code)?;
            req_nat(obj, "nonzero_minors", code)?;
        }
        DomainFindingCode::FutureReqLostTangentDirections => {
            req_str(obj, "name", code)?;
            req_nat(obj, "old_tangent_dim", code)?;
            req_nat(obj, "new_tangent_dim", code)?;
            req_nat(obj, "lost_tangent_count", code)?;
        }
        DomainFindingCode::IntegerObservationInsufficient => {
            req_bool(obj, "empty_family", code)?;
            req_bool(obj, "all_unsolvable", code)?;
            req_bool(obj, "decidability_sufficient", code)?;
        }
        DomainFindingCode::SlotChanged => {
            req_str(obj, "subject", code)?;
            req_str(obj, "field", code)?;
            opt_str_or_null(obj, "before", code)?;
            opt_str_or_null(obj, "after", code)?;
        }
        DomainFindingCode::ImpactedLawDecl => {
            req_str(obj, "qname", code)?;
            req_str(obj, "decl_kind", code)?;
        }
        DomainFindingCode::InvariantRegression | DomainFindingCode::InvariantStillRefuted => {
            req_str(obj, "invariant", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::InvariantDegradedToUndetermined => {
            req_str(obj, "invariant", code)?;
            req_str(obj, "code", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::InvariantFixed
        | DomainFindingCode::GlobalLawViolated
        | DomainFindingCode::NonScalarInvariantViolation => {
            req_str(obj, "invariant", code)?;
        }
        DomainFindingCode::FiniteRepairUnsatisfiable
        | DomainFindingCode::OperationNaturalityConflict
        | DomainFindingCode::MergeSlotConflict
        | DomainFindingCode::DiagramCommutativityRefuted
        | DomainFindingCode::MergedInvariantViolated
        | DomainFindingCode::InconsistentTraceEntries => {
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::CechOverlapConflict => {
            req_str(obj, "conflict", code)?;
        }
        DomainFindingCode::MigrateMigrationPlanRefuted
        | DomainFindingCode::MigratePathRefuted
        | DomainFindingCode::MigrateTransferRefuted
        | DomainFindingCode::ComposeRefuted => {
            req_str_arr(obj, "generators", code)?;
            req_str_arr(obj, "cofactors", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::InternalReplaceRefuted => {
            req_str(obj, "reason", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::CompareReadingDiagnosticsRefuted
        | DomainFindingCode::CompareReadingAtlasRefuted
        | DomainFindingCode::CompareReadingIntegerObstructionRefuted
        | DomainFindingCode::MigrateProtocolRefuted => {
            req_str(obj, "verdict", code)?;
            req_domain_wire(obj, "coeff_domain", code)?;
            req_domain_wire(obj, "point_domain", code)?;
        }
        DomainFindingCode::AliasSortMismatch => {
            req_str(obj, "lhs", code)?;
            req_str(obj, "rhs", code)?;
            req_str(obj, "lhs_sort", code)?;
            req_str(obj, "rhs_sort", code)?;
        }
        DomainFindingCode::AliasUnknownSubject => {
            req_str(obj, "lhs", code)?;
            req_str(obj, "rhs", code)?;
        }
        DomainFindingCode::AliasCollision => {
            req_str(obj, "kind", code)?;
            req_str_arr(obj, "derivation_steps", code)?;
        }
        DomainFindingCode::SeparatingContext => {
            req_str(obj, "sort", code)?;
            req_str(obj, "lhs", code)?;
            req_str(obj, "rhs", code)?;
            req_str(obj, "context_expr", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::MultisourceConflict => {
            req_str_arr(obj, "sources", code)?;
        }
        DomainFindingCode::ConflictSet
        | DomainFindingCode::SupportCandidate
        | DomainFindingCode::InsufficientCandidates => {
            let prio = req_str(obj, "priority", code)?;
            if !matches!(
                prio,
                "high_llm_candidate" | "medium_conflict" | "low_unverified"
            ) {
                return Err(IrError::invalid_envelope(format!(
                    "Finding({code}).detail.priority `{prio}` must be one of high_llm_candidate|medium_conflict|low_unverified"
                )));
            }
            req_str(obj, "kind", code)?;
            req_str_arr(obj, "source_ids", code)?;
            req_str_arr(obj, "candidate_ids", code)?;
            req_str_arr(obj, "origin_kinds", code)?;
            req_str(obj, "reason", code)?;
            req_arr(obj, "locations", code)?;
        }
        DomainFindingCode::FiberSeparationCounterexample => {
            req_str(obj, "target", code)?;
            req_str(obj, "true_subject", code)?;
            req_str(obj, "false_subject", code)?;
            req_obj(obj, "expose_values", code)?;
        }
        DomainFindingCode::FiberCheckScopeWarning => {
            req_str(obj, "warning_kind", code)?;
            req_str(obj, "target", code)?;
            req_str(obj, "message", code)?;
        }
        DomainFindingCode::FalseMatchCounterexample => {
            req_obj(obj, "local_selections", code)?;
            req_str(obj, "mismatched_coord", code)?;
            req_str(obj, "left_patch", code)?;
            req_str(obj, "left_value", code)?;
            req_str(obj, "right_patch", code)?;
            req_str(obj, "right_value", code)?;
            req_bool(obj, "verified", code)?;
        }
        DomainFindingCode::HankelLongWordRefutation => {
            req_str_arr(obj, "word", code)?;
            req_str_arr(obj, "expected", code)?;
            req_str_arr(obj, "predicted", code)?;
        }
        DomainFindingCode::ReconstructedLinearOperator => {
            req_str(obj, "op", code)?;
            req_str(obj, "src", code)?;
            req_str(obj, "dst", code)?;
            req_arr(obj, "matrix", code)?;
        }
        DomainFindingCode::NonIsomorphicRealizations => {
            req_str_arr(obj, "path", code)?;
            req_str(obj, "src", code)?;
            req_str(obj, "dst", code)?;
            req_nat(obj, "length", code)?;
            req_arr(obj, "left_value", code)?;
            req_arr(obj, "right_value", code)?;
        }
        DomainFindingCode::HankelRealizationRefuted => {
            req_str(obj, "trace", code)?;
        }
        DomainFindingCode::ObservationsNonFiniteScheme => {
            req_str(obj, "point_domain", code)?;
        }
        DomainFindingCode::InterpretationBranchAmbiguity => {
            req_obj(obj, "u_pass", code)?;
            req_obj(obj, "u_fail", code)?;
            req_obj(obj, "candidate_assignments", code)?;
            req_str_arr(obj, "separating_observations", code)?;
        }
        DomainFindingCode::AdaptiveTreeRefuted => {
            req_nat(obj, "candidate_count", code)?;
            req_nat(obj, "query_count", code)?;
            req_bool(obj, "distinguishable", code)?;
            req_bool(obj, "tree_verified", code)?;
            req_nat(obj, "dp_states_visited", code)?;
        }
        DomainFindingCode::TlaInvariantViolated
        | DomainFindingCode::TlaDeadlockReached
        | DomainFindingCode::TlaLivenessViolated
        | DomainFindingCode::TlaBoundExceeded => {
            req_str(obj, "module", code)?;
            req_str(obj, "correspondence_kind", code)?;
            req_str(obj, "tlc_verdict", code)?;
            req_str(obj, "snapshot_id", code)?;
            req_bool(obj, "deadlock", code)?;
            req_bool(obj, "type_ok_violated", code)?;
            req_nat(obj, "states_generated", code)?;
            req_nat(obj, "distinct_states", code)?;
            req_nat(obj, "depth", code)?;
            req_nat(obj, "counterexample_length", code)?;
        }
        DomainFindingCode::HandleCandidate => {
            req_nat(obj, "index", code)?;
            req_str(obj, "kind", code)?;
            req_str(obj, "label", code)?;
            let _ = req_key(obj, "payload", code)?;
        }
        DomainFindingCode::StoredHandle => {
            req_str(obj, "handle", code)?;
            req_str(obj, "command", code)?;
            req_str(obj, "ir_digest", code)?;
            req_str(obj, "stored_verdict", code)?;
            req_nat(obj, "candidates_count", code)?;
        }
        DomainFindingCode::EvidenceDoc => {
            let _ = req_key(obj, "inputs", code)?;
            req_str(obj, "ir_digest", code)?;
            req_arr(obj, "applicability_checks", code)?;
            req_obj(obj, "certificates", code)?;
            let _ = req_key(obj, "reevaluation", code)?;
        }
        DomainFindingCode::CliHelp => {
            req_arr(obj, "commands", code)?;
            req_str(obj, "global_flags", code)?;
        }
        DomainFindingCode::VersionInfo => {
            req_str(obj, "version", code)?;
            req_str(obj, "format", code)?;
            req_str(obj, "semantics", code)?;
        }
        DomainFindingCode::WorkspaceInitialized => {
            req_str(obj, "workspace", code)?;
            req_str(obj, "root", code)?;
            req_str(obj, "gitignore_entry", code)?;
        }
        DomainFindingCode::WorkspaceStatus => {
            req_str(obj, "ir_digest", code)?;
            req_arr(obj, "schemas", code)?;
            req_arr(obj, "snapshots", code)?;
            req_arr(obj, "declarations", code)?;
            req_str(obj, "freshness", code)?;
        }
        DomainFindingCode::FormatDiff => {
            req_str(obj, "path", code)?;
        }
        DomainFindingCode::LockMissing => {
            req_bool(obj, "lock_present", code)?;
        }
        DomainFindingCode::SchemaDigestMismatch => {
            req_str(obj, "schema", code)?;
        }
        DomainFindingCode::UnlockedAnchor
        | DomainFindingCode::LineShifted
        | DomainFindingCode::StaleContent
        | DomainFindingCode::MissingFile => {
            req_str(obj, "origin_id", code)?;
            req_str(obj, "path", code)?;
            req_str(obj, "range_label", code)?;
        }
        DomainFindingCode::RelocateSkipped
        | DomainFindingCode::OrphanedLockAnchor
        | DomainFindingCode::ExistingAnchorDriftPreserved => {
            req_str(obj, "path", code)?;
            req_str(obj, "range_label", code)?;
        }
        DomainFindingCode::ExplainObservedFacts => {
            req_str(obj, "handle", code)?;
            req_str(obj, "command", code)?;
            req_str(obj, "stored_verdict", code)?;
            req_str(obj, "ir_digest", code)?;
            req_str(obj, "ir_sync", code)?;
            req_nat(obj, "fact_count", code)?;
            req_nat(obj, "total_fact_count", code)?;
            req_bool(obj, "truncated", code)?;
            req_nat(obj, "omitted_count", code)?;
            req_nat(obj, "missing_fact_count", code)?;
            req_str(obj, "facts_scope", code)?;
            req_arr(obj, "facts", code)?;
        }
        DomainFindingCode::ExplainApplicability => {
            req_bool(obj, "applicability_satisfied", code)?;
            req_str(obj, "scope_kind", code)?;
            req_str(obj, "source_freshness", code)?;
            req_bool(obj, "bounded", code)?;
            req_bool(obj, "vacuously_true_empty_fiber", code)?;
            req_arr(obj, "checks", code)?;
        }
        DomainFindingCode::ExplainBackendAndEvidence => {
            req_str_arr(obj, "backends_used", code)?;
            req_arr(obj, "backend_reasons", code)?;
            req_str_arr(obj, "certificate_keys", code)?;
            req_obj(obj, "certificate_summaries", code)?;
            req_str(obj, "caveat", code)?;
        }
        DomainFindingCode::ExplainReevaluation => {
            req_bool(obj, "reevaluation_verified", code)?;
            let _ = req_key(obj, "reevaluation", code)?;
            req_str(obj, "stored_verdict", code)?;
            req_nat(obj, "candidate_count", code)?;
            req_nat(obj, "findings_count", code)?;
            req_nat(obj, "missing_slots_count", code)?;
        }
        DomainFindingCode::WhyNotFixViolated => {
            req_str(obj, "fix_kind", code)?;
            req_str(obj, "target", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::WhyNotAllowOutOfScope => {
            req_str(obj, "reason", code)?;
            req_str(obj, "subject", code)?;
            req_str(obj, "field", code)?;
            req_str(obj, "assigned", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::WhyNotGoalViolated => {
            req_str(obj, "goal_kind", code)?;
            req_str(obj, "expression", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::WhyNotInvariantViolated => {
            req_str(obj, "invariant", code)?;
            req_obj(obj, "bindings", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::ClosedScopeRepairImpossible
        | DomainFindingCode::RevisionRefuted
        | DomainFindingCode::InterpretationRobustnessRefuted => {
            req_str(obj, "detail", code)?;
            req_obj_or_null(obj, "certificate", code)?;
        }
        DomainFindingCode::CompareReadingLawIncompatibility => {
            req_str(obj, "detail", code)?;
            req_obj(obj, "witness", code)?;
        }
        DomainFindingCode::ProtocolDirectSwitchRejected => {
            req_bool(obj, "rejected", code)?;
            req_str(obj, "detail", code)?;
            req_obj_or_null(obj, "outcome", code)?;
        }
        DomainFindingCode::UnmodeledChangedPath => {
            req_str(obj, "path", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::CoverageGap => {
            req_str(obj, "gap_kind", code)?;
            req_str(obj, "target", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::OpGraphSeparationDeficit => {
            req_arr(obj, "global_component", code)?;
            req_str(obj, "min_added_vertex", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::OpGraphExtensionObstruction => {
            req_arr(obj, "global_component", code)?;
            req_arr(obj, "split_local_components", code)?;
            req_arr(obj, "min_bridge_vertices", code)?;
            req_arr(obj, "min_bridge_edges", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::GoalReferencesPreStateOfAllowedSlot => {
            req_str(obj, "change", code)?;
            req_str(obj, "clause_kind", code)?;
            req_nat(obj, "clause_index", code)?;
            req_str_arr(obj, "slots", code)?;
            req_str_arr(obj, "suggested_primed_slots", code)?;
            req_str(obj, "detail", code)?;
        }
        DomainFindingCode::OutOfScopeSubjectViolations => {
            req_str(obj, "change", code)?;
            req_str(obj, "snapshot", code)?;
            req_str_arr(obj, "out_of_scope_subjects", code)?;
            req_str_arr(obj, "violated_invariants", code)?;
            req_str(obj, "detail", code)?;
        }
    }
    Ok(())
}
