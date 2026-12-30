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

enum FieldCheck {
    Str(&'static str),
    Nat(&'static str),
    Bool(&'static str),
    Obj(&'static str),
    Arr(&'static str),
    StrArr(&'static str),
    OptStrOrNull(&'static str),
    ObjOrNull(&'static str),
    OptNat(&'static str),
    OptBool(&'static str),
    DomainWire(&'static str),
    Any(&'static str),
}

fn check_fields(obj: &WireJsonObject, code: &str, specs: &[FieldCheck]) -> IrResult<()> {
    for spec in specs {
        match *spec {
            FieldCheck::Str(k) => {
                req_str(obj, k, code)?;
            }
            FieldCheck::Nat(k) => req_nat(obj, k, code)?,
            FieldCheck::Bool(k) => req_bool(obj, k, code)?,
            FieldCheck::Obj(k) => req_obj(obj, k, code)?,
            FieldCheck::Arr(k) => req_arr(obj, k, code)?,
            FieldCheck::StrArr(k) => req_str_arr(obj, k, code)?,
            FieldCheck::OptStrOrNull(k) => opt_str_or_null(obj, k, code)?,
            FieldCheck::ObjOrNull(k) => req_obj_or_null(obj, k, code)?,
            FieldCheck::OptNat(k) => opt_nat(obj, k, code)?,
            FieldCheck::OptBool(k) => opt_bool(obj, k, code)?,
            FieldCheck::DomainWire(k) => req_domain_wire(obj, k, code)?,
            FieldCheck::Any(k) => {
                let _ = req_key(obj, k, code)?;
            }
        }
    }
    Ok(())
}

fn validate_domain_finding_detail(
    dc: DomainFindingCode,
    code: &str,
    obj: &WireJsonObject,
) -> IrResult<()> {
    use DomainFindingCode as D;
    use FieldCheck::{
        Any, Arr, Bool, DomainWire, Nat, Obj, ObjOrNull, OptBool, OptNat, OptStrOrNull, Str, StrArr,
    };

    let specs: &[FieldCheck] = match dc {
        D::InvariantViolated => &[
            Str("invariant"),
            Str("target_kind"),
            Obj("bindings"),
            Str("detail"),
            OptNat("violation_index"),
            OptNat("total_violations"),
            OptBool("truncated"),
        ],
        D::PartialRefuted => &[Str("invariant"), Str("target_kind"), Str("detail")],
        D::SafeSchemeCounterexampleWord => &[
            Str("subject"),
            StrArr("word"),
            OptStrOrNull("violating_law"),
        ],
        D::SafeSchemeDualCounterexampleWord => &[
            Str("probe_id"),
            Str("subject"),
            StrArr("word"),
            OptStrOrNull("violating_law"),
        ],
        D::SyzygyLiftDiagnosis | D::ArtinDetectionOrder => &[
            Nat("diagnosed_subset_len"),
            Nat("total_laws_len"),
            Obj("certificate"),
        ],
        D::RationalRelaxationComparison => &[
            Bool("solvable_over_q"),
            Str("particular"),
            Nat("kernel_dim"),
            Bool("verified"),
        ],
        D::FarkasHalfspaceInfeasible => &[
            Arr("eq_multipliers"),
            Arr("ineq_multipliers"),
            Str("rhs_sum"),
            StrArr("iis_constraints"),
            Bool("verified"),
        ],
        D::InteractionAnalysis => &[Arr("minimal_failing_subsets"), StrArr("parameters")],
        D::IntegerPrimePowerUnsolvable => &[Str("task_name"), Bool("all_reeval_verified")],
        D::HenselLocalObstruction => &[
            Str("kind"),
            Str("math_clause"),
            Nat("prime"),
            Nat("exponent"),
            Str("modulus"),
            Nat("nodes_explored"),
            Bool("verified"),
        ],
        D::TowerLim1Obstruction => &[
            Str("kind"),
            Str("math_clause"),
            Nat("period"),
            Bool("finite_stages_solvable"),
            Bool("mittag_leffler_holds"),
            Nat("prime"),
            Nat("cech_torsion_order"),
            Str("residue_class"),
            Bool("verified"),
        ],
        D::GuardedOpDomainConflict => &[
            Str("lhs_state"),
            Str("rhs_state"),
            Str("reason"),
            StrArr("word"),
            Bool("lhs_defined"),
            Bool("rhs_defined"),
            Bool("verified"),
        ],
        D::NormalizationSectionMissing => &[
            Nat("class_index"),
            StrArr("candidate_states"),
            Str("op_name"),
            Str("detail"),
            Bool("verified"),
        ],
        D::NormalizationInfoLoss => &[
            Nat("fiber_class_index"),
            Str("fixed_rep"),
            Nat("kernel_size"),
            Str("detail"),
            Bool("verified"),
        ],
        D::SymmetryLiftH2Obstruction => &[
            Str("kind"),
            StrArr("failing_pair"),
            StrArr("failing_word"),
            Nat("vertical_group_order"),
            Bool("vertical_group_abelian"),
            Str("detail"),
            Bool("verified"),
        ],
        D::ModularDomainExpansionLeak => &[
            Str("kind"),
            Str("target_domain"),
            Nat("intersection_growth_dim"),
            Nat("tor1_coker_dim"),
            StrArr("leaked_witness_vectors"),
            Bool("value_map_descends"),
            Bool("verified"),
        ],
        D::DerivedIntersectionTor1Nonzero => &[
            Str("math_clause"),
            StrArr("vars"),
            Bool("common_solution_exists"),
            Nat("intersection_gb_len"),
            Nat("product_gb_len"),
            StrArr("witness_polys"),
            Bool("verified"),
        ],
        D::SpectralModeMismatch => &[
            Str("math_clause"),
            Str("coarse_char_poly"),
            Str("fine_char_poly"),
            Str("coarse_sqfree"),
            Str("fine_sqfree"),
            Bool("spectra_matched"),
            Bool("sqfree_matched"),
            Bool("verified"),
        ],
        D::SpectralMonodromyObstruction => &[
            Str("math_clause"),
            Str("param_var"),
            Nat("total_degree_z"),
            Nat("separable_degree_z"),
            Str("discriminant"),
            Nat("global_section_count"),
            Bool("global_mode_selectable"),
            Bool("all_roots_split"),
            Bool("verified"),
        ],
        D::FutureReqLiftObstructed => &[
            Str("id"),
            Bool("base_point_valid"),
            Nat("rank_jz"),
            Nat("torsor_dim"),
            Nat("coker_jz_dim"),
            Bool("smooth_chart_exists"),
            Nat("nonzero_minors"),
        ],
        D::FutureReqLostTangentDirections => &[
            Str("name"),
            Nat("old_tangent_dim"),
            Nat("new_tangent_dim"),
            Nat("lost_tangent_count"),
        ],
        D::IntegerObservationInsufficient => &[
            Bool("empty_family"),
            Bool("all_unsolvable"),
            Bool("decidability_sufficient"),
        ],
        D::SlotChanged => &[
            Str("subject"),
            Str("field"),
            OptStrOrNull("before"),
            OptStrOrNull("after"),
        ],
        D::ImpactedLawDecl => &[Str("qname"), Str("decl_kind")],
        D::InvariantRegression | D::InvariantStillRefuted => &[Str("invariant"), Str("detail")],
        D::InvariantDegradedToUndetermined => &[Str("invariant"), Str("code"), Str("detail")],
        D::InvariantFixed | D::GlobalLawViolated | D::NonScalarInvariantViolation => {
            &[Str("invariant")]
        }
        D::FiniteRepairUnsatisfiable
        | D::OperationNaturalityConflict
        | D::MergeSlotConflict
        | D::DiagramCommutativityRefuted
        | D::MergedInvariantViolated
        | D::InconsistentTraceEntries => &[Str("detail")],
        D::CechOverlapConflict => &[Str("conflict")],
        D::MigrateMigrationPlanRefuted
        | D::MigratePathRefuted
        | D::MigrateTransferRefuted
        | D::ComposeRefuted => &[StrArr("generators"), StrArr("cofactors"), Bool("verified")],
        D::InternalReplaceRefuted => &[Str("reason"), Str("detail")],
        D::CompareReadingDiagnosticsRefuted
        | D::CompareReadingAtlasRefuted
        | D::CompareReadingIntegerObstructionRefuted
        | D::MigrateProtocolRefuted => &[
            Str("verdict"),
            DomainWire("coeff_domain"),
            DomainWire("point_domain"),
        ],
        D::AliasSortMismatch => &[Str("lhs"), Str("rhs"), Str("lhs_sort"), Str("rhs_sort")],
        D::AliasUnknownSubject => &[Str("lhs"), Str("rhs")],
        D::AliasCollision => &[Str("kind"), StrArr("derivation_steps")],
        D::SeparatingContext => &[
            Str("sort"),
            Str("lhs"),
            Str("rhs"),
            Str("context_expr"),
            Bool("verified"),
        ],
        D::MultisourceConflict => &[StrArr("sources")],
        D::ConflictSet | D::SupportCandidate | D::InsufficientCandidates => {
            let prio = req_str(obj, "priority", code)?;
            if !matches!(
                prio,
                "high_llm_candidate" | "medium_conflict" | "low_unverified"
            ) {
                return Err(IrError::invalid_envelope(format!(
                    "Finding({code}).detail.priority `{prio}` must be one of high_llm_candidate|medium_conflict|low_unverified"
                )));
            }
            &[
                Str("kind"),
                StrArr("source_ids"),
                StrArr("candidate_ids"),
                StrArr("origin_kinds"),
                Str("reason"),
                Arr("locations"),
            ]
        }
        D::FiberSeparationCounterexample => &[
            Str("target"),
            Str("true_subject"),
            Str("false_subject"),
            Obj("expose_values"),
        ],
        D::FiberCheckScopeWarning => &[Str("warning_kind"), Str("target"), Str("message")],
        D::FalseMatchCounterexample => &[
            Obj("local_selections"),
            Str("mismatched_coord"),
            Str("left_patch"),
            Str("left_value"),
            Str("right_patch"),
            Str("right_value"),
            Bool("verified"),
        ],
        D::HankelLongWordRefutation => &[StrArr("word"), StrArr("expected"), StrArr("predicted")],
        D::ReconstructedLinearOperator => &[Str("op"), Str("src"), Str("dst"), Arr("matrix")],
        D::NonIsomorphicRealizations => &[
            StrArr("path"),
            Str("src"),
            Str("dst"),
            Nat("length"),
            Arr("left_value"),
            Arr("right_value"),
        ],
        D::HankelRealizationRefuted => &[Str("trace")],
        D::ObservationsNonFiniteScheme => &[Str("point_domain")],
        D::InterpretationBranchAmbiguity => &[
            Obj("u_pass"),
            Obj("u_fail"),
            Obj("candidate_assignments"),
            StrArr("separating_observations"),
        ],
        D::AdaptiveTreeRefuted => &[
            Nat("candidate_count"),
            Nat("query_count"),
            Bool("distinguishable"),
            Bool("tree_verified"),
            Nat("dp_states_visited"),
        ],
        D::TlaInvariantViolated
        | D::TlaDeadlockReached
        | D::TlaLivenessViolated
        | D::TlaBoundExceeded => &[
            Str("module"),
            Str("correspondence_kind"),
            Str("tlc_verdict"),
            Str("snapshot_id"),
            Bool("deadlock"),
            Bool("type_ok_violated"),
            Nat("states_generated"),
            Nat("distinct_states"),
            Nat("depth"),
            Nat("counterexample_length"),
        ],
        D::HandleCandidate => &[Nat("index"), Str("kind"), Str("label"), Any("payload")],
        D::StoredHandle => &[
            Str("handle"),
            Str("command"),
            Str("ir_digest"),
            Str("stored_verdict"),
            Nat("candidates_count"),
        ],
        D::EvidenceDoc => &[
            Any("inputs"),
            Str("ir_digest"),
            Arr("applicability_checks"),
            Obj("certificates"),
            Any("reevaluation"),
        ],
        D::CliHelp => &[Arr("commands"), Str("global_flags")],
        D::VersionInfo => &[Str("version"), Str("format"), Str("semantics")],
        D::WorkspaceInitialized => &[Str("workspace"), Str("root"), Str("gitignore_entry")],
        D::WorkspaceStatus => &[
            Str("ir_digest"),
            Arr("schemas"),
            Arr("snapshots"),
            Arr("declarations"),
            Str("freshness"),
        ],
        D::FormatDiff => &[Str("path")],
        D::LockMissing => &[Bool("lock_present")],
        D::SchemaDigestMismatch => &[Str("schema")],
        D::UnlockedAnchor | D::LineShifted | D::StaleContent | D::MissingFile => {
            &[Str("origin_id"), Str("path"), Str("range_label")]
        }
        D::RelocateSkipped | D::OrphanedLockAnchor | D::ExistingAnchorDriftPreserved => {
            &[Str("path"), Str("range_label")]
        }
        D::ExplainObservedFacts => &[
            Str("handle"),
            Str("command"),
            Str("stored_verdict"),
            Str("ir_digest"),
            Str("ir_sync"),
            Nat("fact_count"),
            Nat("total_fact_count"),
            Bool("truncated"),
            Nat("omitted_count"),
            Nat("missing_fact_count"),
            Str("facts_scope"),
            Arr("facts"),
        ],
        D::ExplainApplicability => &[
            Bool("applicability_satisfied"),
            Str("scope_kind"),
            Str("source_freshness"),
            Bool("bounded"),
            Bool("vacuously_true_empty_fiber"),
            Arr("checks"),
        ],
        D::ExplainBackendAndEvidence => &[
            StrArr("backends_used"),
            Arr("backend_reasons"),
            StrArr("certificate_keys"),
            Obj("certificate_summaries"),
            Str("caveat"),
        ],
        D::ExplainReevaluation => &[
            Bool("reevaluation_verified"),
            Any("reevaluation"),
            Str("stored_verdict"),
            Nat("candidate_count"),
            Nat("findings_count"),
            Nat("missing_slots_count"),
        ],
        D::WhyNotFixViolated => &[Str("fix_kind"), Str("target"), Str("detail")],
        D::WhyNotAllowOutOfScope => &[
            Str("reason"),
            Str("subject"),
            Str("field"),
            Str("assigned"),
            Str("detail"),
        ],
        D::WhyNotGoalViolated => &[Str("goal_kind"), Str("expression"), Str("detail")],
        D::WhyNotInvariantViolated => &[Str("invariant"), Obj("bindings"), Str("detail")],
        D::ClosedScopeRepairImpossible
        | D::RevisionRefuted
        | D::InterpretationRobustnessRefuted => &[Str("detail"), ObjOrNull("certificate")],
        D::CompareReadingLawIncompatibility => &[Str("detail"), Obj("witness")],
        D::ProtocolDirectSwitchRejected => &[Bool("rejected"), Str("detail"), ObjOrNull("outcome")],
        D::UnmodeledChangedPath => &[Str("path"), Str("detail")],
        D::CoverageGap => &[Str("gap_kind"), Str("target"), Str("detail")],
        D::OpGraphSeparationDeficit => &[
            Arr("global_component"),
            Str("min_added_vertex"),
            Str("detail"),
        ],
        D::OpGraphExtensionObstruction => &[
            Arr("global_component"),
            Arr("split_local_components"),
            Arr("min_bridge_vertices"),
            Arr("min_bridge_edges"),
            Str("detail"),
        ],
        D::GoalReferencesPreStateOfAllowedSlot => &[
            Str("change"),
            Str("clause_kind"),
            Nat("clause_index"),
            StrArr("slots"),
            StrArr("suggested_primed_slots"),
            Str("detail"),
        ],
        D::OutOfScopeSubjectViolations => &[
            Str("change"),
            Str("snapshot"),
            StrArr("out_of_scope_subjects"),
            StrArr("violated_invariants"),
            Str("detail"),
        ],
    };
    check_fields(obj, code, specs)
}
