//! 通常 `reading` の線形 `law` / `view` から `CheckedRevisionTask`（および SNF 再利用用線形系）を抽出・変換する。

use super::BridgeOutcome;
use super::expr::{ExprLowerCtx, lower_law_equalities, type_to_coeff_domain};
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::algebra::snf::{SnfFactorizationQ, SnfFactorizationZ};
use crate::convert::{ObservedLookup, ShigureBindings, resolve_observed_coord_bound};
use crate::ir::presentation::CoordValue;
use crate::ir::provenance::{OriginKind, Provenance, SourceRef};
use crate::ir::result::SilenceReason;
use crate::ir::revision::{
    CheckedRevisionTask, RevisionCoordSpec, RevisionKind, RevisionSideSpec, RevisionTaskSpec,
    SnfRevisionSpec,
};
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::ir::validate::{CheckedShigureTask, ValidationError};
use archsig_common::types::Type;
use archsig_input::input::CheckedInputs;
use archsig_input::law::CheckedLaw;
use archsig_input::law::ast::Role;
use archsig_input::law::model::Signature;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// 多項式系が線形（各変数 1 次以下）である場合に `(A, b)`（`A x = b`）を抽出した結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedLinearSystem {
    pub coeff_domain: CoeffDomain,
    pub var_names: Vec<String>,
    pub matrix: Vec<Vec<ScalarLit>>,
    pub rhs: Vec<ScalarLit>,
}

/// Reading 宣言名または Entity 宣言名から対象 `Reading` と主 Entity を解決する。
pub fn resolve_reading_revision_scope(
    inputs: &CheckedInputs,
    requested: &str,
) -> Result<String, ValidationError> {
    let decls = inputs.law().declarations();
    if let Some(d) = decls.get(requested) {
        return Ok(d.reading.clone());
    }
    let reading_prefix = format!("{requested}.");
    if decls.keys().any(|k| k.starts_with(&reading_prefix)) {
        return Ok(requested.to_owned());
    }
    let suffix = format!(".{requested}");
    let short_matches: Vec<&str> = decls
        .iter()
        .filter(|(k, _)| k.ends_with(&suffix))
        .map(|(_, d)| d.reading.as_str())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    match short_matches.as_slice() {
        [only] => Ok((*only).to_owned()),
        many if many.len() > 1 => Err(ValidationError::ConversionError {
            detail: format!(
                "ambiguous declaration `{requested}` across multiple readings ({}); specify `Reading`",
                many.join(", ")
            ),
        }),
        _ => Err(ValidationError::UnknownRef {
            kind: "reading",
            name: requested.to_owned(),
            context: "ReadingBridge::revision".to_owned(),
        }),
    }
}

/// 単一 `CheckedInputs` と 2 つのスナップショットから `CheckedRevisionTask` を構築する。
pub fn lower_reading_revision_single(
    inputs: &CheckedInputs,
    decl_name: &str,
    before_snapshot: &str,
    after_snapshot: &str,
    bindings: &ShigureBindings,
) -> BridgeOutcome<CheckedRevisionTask> {
    lower_reading_revision(
        inputs,
        inputs,
        decl_name,
        Some(before_snapshot),
        Some(after_snapshot),
        bindings,
    )
}

/// 前後の通常 `reading` 入力と ArchMap から AAT 第19章 `CheckedRevisionTask` を自動生成する。
pub fn lower_reading_revision(
    before_inputs: &CheckedInputs,
    after_inputs: &CheckedInputs,
    decl_name: &str,
    before_snapshot: Option<&str>,
    after_snapshot: Option<&str>,
    bindings: &ShigureBindings,
) -> BridgeOutcome<CheckedRevisionTask> {
    let before_reading = match resolve_reading_revision_scope(before_inputs, decl_name) {
        Ok(r) => r,
        Err(e) => return BridgeOutcome::Error(e),
    };
    let after_reading = match resolve_reading_revision_scope(after_inputs, decl_name) {
        Ok(r) => r,
        Err(e) => return BridgeOutcome::Error(e),
    };

    let (before_entity, before_domain, before_fields, before_eqs, before_origins) =
        match collect_reading_equations(before_inputs.law(), &before_reading) {
            Ok(v) => v,
            Err(BridgeOutcome::Unsupported(r)) => return BridgeOutcome::Unsupported(r),
            Err(BridgeOutcome::Error(e)) => return BridgeOutcome::Error(e),
            Err(BridgeOutcome::Lowered(_)) => unreachable!(),
        };
    let (after_entity, after_domain, after_fields, after_eqs, after_origins) =
        match collect_reading_equations(after_inputs.law(), &after_reading) {
            Ok(v) => v,
            Err(BridgeOutcome::Unsupported(r)) => return BridgeOutcome::Unsupported(r),
            Err(BridgeOutcome::Error(e)) => return BridgeOutcome::Error(e),
            Err(BridgeOutcome::Lowered(_)) => unreachable!(),
        };

    if before_entity != after_entity {
        return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
            condition: "revision_same_entity".to_owned(),
            detail: format!(
                "before entity `{before_entity}` differs from after entity `{after_entity}`"
            ),
        });
    }
    if before_domain != after_domain {
        return BridgeOutcome::Unsupported(SilenceReason::UnsupportedCoeffRing {
            domain: after_domain,
            detail: format!("coefficient domain changed from `{before_domain}`"),
        });
    }
    if !matches!(before_domain, CoeffDomain::Z | CoeffDomain::Q) {
        return BridgeOutcome::Unsupported(SilenceReason::UnsupportedCoeffRing {
            domain: before_domain,
            detail: "automatic revision SNF bridge supports Z or Q coefficient domains".to_owned(),
        });
    }

    let mut all_fields: BTreeSet<String> = before_fields.into_iter().collect();
    all_fields.extend(after_fields);
    let coord_order: Vec<String> = all_fields.into_iter().collect();

    let (m_before, rhs_before) =
        match equations_to_linear_system(&before_eqs, &coord_order, &before_domain) {
            Ok(v) => v,
            Err(reason) => return BridgeOutcome::Unsupported(reason),
        };
    let (m_after, rhs_after) =
        match equations_to_linear_system(&after_eqs, &coord_order, &before_domain) {
            Ok(v) => v,
            Err(reason) => return BridgeOutcome::Unsupported(reason),
        };

    let law_ref =
        SourceRef::new("law", OriginKind::HumanAdopted).with_law_declaration(&before_reading);
    let mut origins: BTreeSet<SourceRef> =
        before_origins.into_iter().chain(after_origins).collect();
    origins.insert(law_ref.clone());
    let mut missing_slots = Vec::new();

    let before_assignments = match resolve_side_assignments(
        before_inputs,
        &before_entity,
        &coord_order,
        before_snapshot,
        bindings,
        &before_domain,
        &law_ref,
        &mut origins,
        &mut missing_slots,
    ) {
        Ok(m) => m,
        Err(e) => return BridgeOutcome::Error(e),
    };
    let after_assignments = match resolve_side_assignments(
        after_inputs,
        &after_entity,
        &coord_order,
        after_snapshot,
        bindings,
        &before_domain,
        &law_ref,
        &mut origins,
        &mut missing_slots,
    ) {
        Ok(m) => m,
        Err(e) => return BridgeOutcome::Error(e),
    };

    let zero_lit = match &before_domain {
        CoeffDomain::Z => ScalarLit::Z(BigInt::zero()),
        CoeffDomain::Q => ScalarLit::Q {
            num: BigInt::zero(),
            den: BigInt::one(),
        },
        CoeffDomain::Fp(p) => ScalarLit::Fp {
            value: num_bigint::BigUint::zero(),
            modulus: p.clone(),
        },
    };
    let coords: Vec<RevisionCoordSpec> = coord_order
        .iter()
        .map(|cid| {
            let mut vals = Vec::new();
            if let Some(v) = before_assignments.get(cid) {
                vals.push(v.clone());
            }
            if let Some(v) = after_assignments.get(cid)
                && !vals.contains(v)
            {
                vals.push(v.clone());
            }
            if vals.is_empty() {
                vals.push(zero_lit.clone());
            }
            RevisionCoordSpec {
                id: cid.clone(),
                domain_values: vals,
            }
        })
        .collect();

    let same_op = m_before == m_after;
    let same_rhs = rhs_before == rhs_after;
    let snf_spec = if !m_before.is_empty() && !m_after.is_empty() {
        Some(SnfRevisionSpec {
            coeff_domain: before_domain.clone(),
            m_before,
            m_after,
            num_cols: coord_order.len(),
            rhs_before,
            rhs_after,
            op_in_common_p0: same_op,
            op_uniquely_determined: true,
            force_reuse_existing_snf: false,
            origin_label_only: same_op && same_rhs && before_assignments == after_assignments,
        })
    } else {
        None
    };

    let spec = RevisionTaskSpec {
        name: format!("{after_reading}::revision"),
        kind: RevisionKind::Span,
        coeff_domain: before_domain,
        coords,
        shared_constraints: vec![],
        before: RevisionSideSpec {
            assignments: before_assignments,
            extra_constraints: vec![],
        },
        after: RevisionSideSpec {
            assignments: after_assignments,
            extra_constraints: vec![],
        },
        explicit_delta_coords: vec![],
        probes: vec![],
        snf_spec,
        max_completions: 0,
        provenance: Provenance::new(origins.into_iter().collect(), vec![]),
        undeclared_unobserved_slots: missing_slots,
    };

    match CheckedRevisionTask::validate(spec) {
        Ok(task) => BridgeOutcome::Lowered(task),
        Err(err) => BridgeOutcome::Error(err),
    }
}

/// 任意の `CheckedShigureTask`（`reading` 自動 lowering / 明示 `shigure` 共通）から
/// 保存義務の線形係数を抽出する（`reobserve` の AAT 19.3 SNF 再利用判定用）。
pub fn extract_task_linear_system(task: &CheckedShigureTask) -> Option<ExtractedLinearSystem> {
    let dom = &task.change_spec().coeff_domain;
    if !matches!(dom, CoeffDomain::Z | CoeffDomain::Q) {
        return None;
    }
    let var_names: Vec<String> = task
        .change_spec()
        .parameters
        .iter()
        .map(|p| p.name.clone())
        .collect();
    if var_names.is_empty() {
        return None;
    }
    let obligations =
        crate::solver::preservation::build_preservation_obligations(task.pair()).ok()?;
    let mut all_polys = Vec::new();
    for ob in &obligations {
        all_polys.push(ob.target.clone());
    }
    let (matrix, rhs) = equations_to_linear_system(&all_polys, &var_names, dom).ok()?;
    if matrix.is_empty() {
        return None;
    }
    Some(ExtractedLinearSystem {
        coeff_domain: dom.clone(),
        var_names,
        matrix,
        rhs,
    })
}

/// 2 つの線形系の作用素行列を比較し、AAT 19.3（定理 19.7）に基づき SNF 再利用可能かを計算する。
pub fn compute_linear_snf_reuse(
    before: &ExtractedLinearSystem,
    after: &ExtractedLinearSystem,
) -> Option<(bool, bool, bool)> {
    if before.coeff_domain != after.coeff_domain || before.var_names != after.var_names {
        return None;
    }
    let reused_snf = before.matrix == after.matrix;
    match &before.coeff_domain {
        CoeffDomain::Z => {
            let m_b: Vec<Vec<BigInt>> = before
                .matrix
                .iter()
                .map(|r| r.iter().filter_map(lit_to_bigint).collect())
                .collect();
            let m_a: Vec<Vec<BigInt>> = after
                .matrix
                .iter()
                .map(|r| r.iter().filter_map(lit_to_bigint).collect())
                .collect();
            let r_a: Vec<BigInt> = after.rhs.iter().filter_map(lit_to_bigint).collect();
            let factor = SnfFactorizationZ::compute(
                if reused_snf { &m_b } else { &m_a },
                after.var_names.len(),
            )
            .ok()?;
            let sol_a = factor.solve_rhs(&m_a, &r_a).ok()?;
            Some((
                reused_snf,
                factor.umv_verified && factor.unimodular_verified && factor.divisibility_verified,
                sol_a.reeval_verified,
            ))
        }
        CoeffDomain::Q => {
            let m_b: Vec<Vec<Rat>> = before
                .matrix
                .iter()
                .map(|r| {
                    r.iter()
                        .map(scalar_lit_to_rat)
                        .collect::<Result<Vec<_>, _>>()
                })
                .collect::<Result<Vec<_>, _>>()
                .ok()?;
            let m_a: Vec<Vec<Rat>> = after
                .matrix
                .iter()
                .map(|r| {
                    r.iter()
                        .map(scalar_lit_to_rat)
                        .collect::<Result<Vec<_>, _>>()
                })
                .collect::<Result<Vec<_>, _>>()
                .ok()?;
            let r_a: Vec<Rat> = after
                .rhs
                .iter()
                .map(scalar_lit_to_rat)
                .collect::<Result<Vec<_>, _>>()
                .ok()?;
            let factor = SnfFactorizationQ::compute(
                if reused_snf { &m_b } else { &m_a },
                after.var_names.len(),
            )
            .ok()?;
            let sol_a = factor.solve_rhs(&m_a, &r_a).ok()?;
            Some((
                reused_snf,
                factor.umv_verified && factor.invertible_verified,
                sol_a.reeval_verified,
            ))
        }
        CoeffDomain::Fp(_) => None,
    }
}

fn lit_to_bigint(l: &ScalarLit) -> Option<BigInt> {
    match l {
        ScalarLit::Z(n) => Some(n.clone()),
        _ => None,
    }
}

#[allow(clippy::type_complexity, clippy::result_large_err)]
fn collect_reading_equations(
    law: &CheckedLaw,
    reading: &str,
) -> Result<
    (
        String,
        CoeffDomain,
        Vec<String>,
        Vec<PolyExpr>,
        BTreeSet<SourceRef>,
    ),
    BridgeOutcome<CheckedRevisionTask>,
> {
    let mut target_entity: Option<String> = None;
    for d in law.declarations().values() {
        if d.reading != reading {
            continue;
        }
        let params = match &d.signature {
            Signature::Law { params, .. }
            | Signature::View { params, .. }
            | Signature::Change { params, .. } => params,
            _ => continue,
        };
        if let Some(first) = params.first()
            && let Type::Ref(ent) = &first.ty
        {
            target_entity = Some(ent.to_string());
            break;
        }
    }
    let Some(entity_full) = target_entity else {
        return Err(BridgeOutcome::Unsupported(
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "revision_reading_entity".to_owned(),
                detail: format!("reading `{reading}` has no single-entity declarations"),
            },
        ));
    };
    let Some(def_decl) = law.definitions().declarations().get(&entity_full) else {
        return Err(BridgeOutcome::Error(ValidationError::UnknownRef {
            kind: "entity declaration",
            name: entity_full,
            context: reading.to_owned(),
        }));
    };
    let Some((ep, ef)) = def_decl.signature.record_fields() else {
        return Err(BridgeOutcome::Unsupported(
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "revision_entity_fields".to_owned(),
                detail: format!("entity `{entity_full}` has no fields"),
            },
        ));
    };
    let mut domains = BTreeSet::new();
    let mut field_names = Vec::new();
    let mut domain = None;
    for f in ep.iter().chain(ef) {
        if let Some(dom) = type_to_coeff_domain(&f.ty) {
            domains.insert(dom.to_string());
            domain = Some(dom);
            field_names.push(f.name.to_string());
        }
    }
    if domains.len() != 1 {
        return Err(BridgeOutcome::Unsupported(
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "uniform_coeff_domain".to_owned(),
                detail: format!("entity `{entity_full}` must have one scalar coefficient domain"),
            },
        ));
    }
    let coeff_domain = domain.expect("len == 1");
    let scalar_set: BTreeSet<String> = field_names.iter().cloned().collect();
    let empty_params = BTreeSet::new();
    let mut eqs = Vec::new();
    let mut origins = BTreeSet::new();

    for (dname, d) in law.declarations() {
        if d.reading != reading {
            continue;
        }
        if let Signature::Law {
            role: Role::Required,
            params,
            guard,
            body,
        } = &d.signature
        {
            if guard.is_some()
                || params.len() != 1
                || params[0].ty != Type::Ref(entity_full.clone())
            {
                return Err(BridgeOutcome::Unsupported(
                    SilenceReason::ApplicabilityConditionNotMet {
                        condition: "revision_linear_law".to_owned(),
                        detail: format!("required law `{dname}` is outside linear revision bridge"),
                    },
                ));
            }
            let ctx = ExprLowerCtx {
                law,
                domain: &coeff_domain,
                entity_full: &entity_full,
                root_param: &params[0].name,
                scalar_coords: &scalar_set,
                param_vars: &empty_params,
                local_vars: BTreeMap::new(),
                active_views: BTreeSet::new(),
                depth: 0,
                decl_name: dname,
            };
            match lower_law_equalities(&ctx, *body) {
                Ok(more) => eqs.extend(more),
                Err(r) => return Err(BridgeOutcome::Unsupported(r)),
            }
            origins.insert(
                SourceRef::new("law", OriginKind::HumanAdopted).with_law_declaration(dname),
            );
        }
    }

    Ok((entity_full, coeff_domain, field_names, eqs, origins))
}

#[allow(clippy::too_many_arguments)]
fn resolve_side_assignments(
    inputs: &CheckedInputs,
    entity_full: &str,
    coord_names: &[String],
    snapshot_id: Option<&str>,
    bindings: &ShigureBindings,
    domain: &CoeffDomain,
    law_ref: &SourceRef,
    origins: &mut BTreeSet<SourceRef>,
    missing_slots: &mut Vec<String>,
) -> Result<BTreeMap<String, ScalarLit>, ValidationError> {
    let archmap = inputs.archmap();
    let has_subject = archmap.snapshots().iter().any(|s| {
        snapshot_id.is_none_or(|sid| sid == s.id)
            && s.subjects
                .iter()
                .any(|subj| subj.ty.as_str() == entity_full)
    });
    if !has_subject && snapshot_id.is_none() && bindings.subject_bindings.is_empty() {
        return Ok(BTreeMap::new());
    }
    let mut out = BTreeMap::new();
    for cname in coord_names {
        let field_full = format!("{entity_full}.{cname}");
        let (cv, refs) = resolve_observed_coord_bound(
            archmap,
            snapshot_id,
            bindings,
            Some(cname),
            ObservedLookup::Entity {
                entity: entity_full,
                field: &field_full,
            },
            domain,
            law_ref,
        )?;
        for r in refs {
            origins.insert(r);
        }
        match cv {
            CoordValue::Observed(lit) => {
                out.insert(cname.clone(), lit);
            }
            CoordValue::Missing => {
                if !missing_slots.contains(&field_full) {
                    missing_slots.push(field_full);
                }
            }
            CoordValue::Symbolic => {}
        }
    }
    Ok(out)
}

#[derive(Clone)]
struct AffineForm {
    coeffs: BTreeMap<String, Rat>,
    constant: Rat,
}

impl AffineForm {
    fn constant(r: Rat) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: r,
        }
    }
    fn var(name: &str) -> Self {
        Self {
            coeffs: BTreeMap::from([(name.to_owned(), Rat::one())]),
            constant: Rat::zero(),
        }
    }
    fn add(&self, rhs: &Self) -> Self {
        let mut coeffs = self.coeffs.clone();
        for (k, v) in &rhs.coeffs {
            let next = coeffs.get(k).cloned().unwrap_or_else(Rat::zero).add_ref(v);
            if next.coeff_is_zero() {
                coeffs.remove(k);
            } else {
                coeffs.insert(k.clone(), next);
            }
        }
        Self {
            coeffs,
            constant: self.constant.add_ref(&rhs.constant),
        }
    }
    fn neg(&self) -> Self {
        Self {
            coeffs: self
                .coeffs
                .iter()
                .map(|(k, v)| (k.clone(), v.neg_ref()))
                .collect(),
            constant: self.constant.neg_ref(),
        }
    }
    fn mul(&self, rhs: &Self) -> Option<Self> {
        if self.coeffs.is_empty() {
            let c = &self.constant;
            return Some(Self {
                coeffs: rhs
                    .coeffs
                    .iter()
                    .filter_map(|(k, v)| {
                        let m = v.mul_ref(c);
                        (!m.coeff_is_zero()).then(|| (k.clone(), m))
                    })
                    .collect(),
                constant: rhs.constant.mul_ref(c),
            });
        }
        if rhs.coeffs.is_empty() {
            return rhs.mul(self);
        }
        None
    }
}

fn scalar_lit_to_rat(lit: &ScalarLit) -> Result<Rat, SilenceReason> {
    match lit {
        ScalarLit::Z(z) => Ok(Rat::from_int(z.clone())),
        ScalarLit::Q { num, den } => Rat::new(num.clone(), den.clone()).ok_or_else(|| {
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "nonzero_denominator".to_owned(),
                detail: "zero denominator in rational scalar".to_owned(),
            }
        }),
        ScalarLit::Fp { modulus, .. } => Err(SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Fp(modulus.clone()),
            detail: "SNF linear bridge requires Z or Q domain".to_owned(),
        }),
    }
}

fn poly_to_affine(expr: &PolyExpr) -> Result<AffineForm, SilenceReason> {
    match expr {
        PolyExpr::Const(lit) => Ok(AffineForm::constant(scalar_lit_to_rat(lit)?)),
        PolyExpr::StateVar(v) | PolyExpr::ArgVar(v) | PolyExpr::ParamVar(v) => {
            Ok(AffineForm::var(v))
        }
        PolyExpr::Neg(a) => Ok(poly_to_affine(a)?.neg()),
        PolyExpr::Add(a, b) => Ok(poly_to_affine(a)?.add(&poly_to_affine(b)?)),
        PolyExpr::Sub(a, b) => Ok(poly_to_affine(a)?.add(&poly_to_affine(b)?.neg())),
        PolyExpr::Mul(a, b) => poly_to_affine(a)?.mul(&poly_to_affine(b)?).ok_or_else(|| {
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "linear_operator_only".to_owned(),
                detail: "nonlinear polynomial expression cannot be lowered to SNF linear operator"
                    .to_owned(),
            }
        }),
        PolyExpr::Pow(a, e) => {
            if *e == 0 {
                Ok(AffineForm::constant(Rat::one()))
            } else if *e == 1 {
                poly_to_affine(a)
            } else {
                let inner = poly_to_affine(a)?;
                if !inner.coeffs.is_empty() {
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "linear_operator_only".to_owned(),
                        detail: "power >= 2 of coordinate is nonlinear".to_owned(),
                    });
                }
                let mut acc = AffineForm::constant(Rat::one());
                for _ in 0..*e {
                    acc = acc.mul(&inner).expect("constant power");
                }
                Ok(acc)
            }
        }
        PolyExpr::Unobserved { slot, .. } => Err(SilenceReason::UnobservedDependency {
            slots: vec![slot.clone()],
        }),
    }
}

#[allow(clippy::type_complexity)]
fn equations_to_linear_system(
    eqs: &[PolyExpr],
    var_names: &[String],
    domain: &CoeffDomain,
) -> Result<(Vec<Vec<ScalarLit>>, Vec<ScalarLit>), SilenceReason> {
    let mut matrix = Vec::with_capacity(eqs.len());
    let mut rhs = Vec::with_capacity(eqs.len());
    for eq in eqs {
        let aff = poly_to_affine(eq)?;
        for k in aff.coeffs.keys() {
            if !var_names.contains(k) {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "linear_vars_closed".to_owned(),
                    detail: format!("variable `{k}` is outside tracked coordinates"),
                });
            }
        }
        match domain {
            CoeffDomain::Q => {
                let row = var_names
                    .iter()
                    .map(|v| {
                        let r = aff.coeffs.get(v).cloned().unwrap_or_else(Rat::zero);
                        ScalarLit::Q {
                            num: r.num().clone(),
                            den: r.den().clone(),
                        }
                    })
                    .collect();
                let neg_c = aff.constant.neg_ref();
                matrix.push(row);
                rhs.push(ScalarLit::Q {
                    num: neg_c.num().clone(),
                    den: neg_c.den().clone(),
                });
            }
            CoeffDomain::Z => {
                // Q 係数の分母を最小公倍数で払って Z 係数系へ正確に換算する。
                let mut lcm_den = BigInt::one();
                for r in aff.coeffs.values().chain(std::iter::once(&aff.constant)) {
                    let g = lcm_den.gcd(r.den());
                    lcm_den = (&lcm_den / g) * r.den();
                }
                if lcm_den.is_negative() {
                    lcm_den = -lcm_den;
                }
                let row = var_names
                    .iter()
                    .map(|v| {
                        let r = aff.coeffs.get(v).cloned().unwrap_or_else(Rat::zero);
                        ScalarLit::Z(r.num() * (&lcm_den / r.den()))
                    })
                    .collect();
                let neg_c = aff.constant.neg_ref();
                matrix.push(row);
                rhs.push(ScalarLit::Z(neg_c.num() * (&lcm_den / neg_c.den())));
            }
            CoeffDomain::Fp(_) => {
                return Err(SilenceReason::UnsupportedCoeffRing {
                    domain: domain.clone(),
                    detail: "SNF linear bridge requires Z or Q domain".to_owned(),
                });
            }
        }
    }
    Ok((matrix, rhs))
}
