//! `triage`・`diff` 共用 制約低下器（`RevisionConstraintLowerer`）：
//! 1 引数 subject 座標収集・線形制約行低下・有限 `AllowedTuples` 直積評価を共通化する。

use crate::inv_subject_collect::{SubjectCollectCtx, collect_subjects_for_1param_inv};
use crate::inv_support::{
    DepAnalysisMode, InvSupportInfo, entity_matches_qname, subject_matches_inv,
};
use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, formula_to_poly_equations, poly_to_affine_row,
    scalar_to_ir_value_in_ir,
};
use crate::snapshot_ref_graph::SnapshotRefGraph;
use archsig_common::control::{Checkpoint, Control};
use archsig_eval::{EvalError, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::model::{IrSnapshot, IrSubject};
use archsig_ir::{IrInvariant, ResourceLimitInfo, SnapshotOverlay, UndeterminedCode, UnifiedIr};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct RevisionConstraintLowerer<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) domain: &'a CoeffDomain,
    pub(crate) field_types: &'a BTreeMap<String, ResolvedType>,
    pub(crate) text_codecs: Option<&'a BTreeMap<String, Vec<String>>>,
    pub(crate) dep_mode: DepAnalysisMode,
    pub(crate) control: &'a Control,
}

#[derive(Clone, Debug)]
pub(crate) struct RevisionStopInfo {
    pub(crate) code: UndeterminedCode,
    pub(crate) limit_info: Option<ResourceLimitInfo>,
    pub(crate) missing_slots: BTreeSet<SlotKey>,
    pub(crate) detail: String,
}

pub(crate) struct AllowedTupleEvalResult {
    pub(crate) valid_tuples: Vec<Vec<ScalarLit>>,
    pub(crate) hit_missing: bool,
    pub(crate) expandable_missing: BTreeSet<SlotKey>,
}

pub(crate) enum MissingTuplePolicy {
    /// `triage`: 欠測座標が展開可能なら中断して通知し、展開不能かつ `missing` が非空なら保守的にタプルを許可する。
    KeepAndReportMissing {
        known_expandable_coords: BTreeSet<String>,
        related_coord_set: BTreeSet<String>,
    },
    /// `diff`: 未観測依存を含む候補タプルをスキップする。
    SkipMissing,
}

pub(crate) struct AllowedTupleEvalSpec<'a> {
    pub(crate) snap_id: &'a str,
    pub(crate) inv: &'a IrInvariant,
    pub(crate) base_overlay: Option<&'a SnapshotOverlay>,
    pub(crate) insert_as_opt: bool,
    pub(crate) bindings: &'a BTreeMap<String, (String, String)>,
    pub(crate) related_coords: &'a [(String, String, String)],
    pub(crate) per_coord_vals: &'a [Vec<ScalarLit>],
    pub(crate) limit_label: &'a str,
    pub(crate) missing_policy: MissingTuplePolicy,
    pub(crate) suppress_other_undetermined: bool,
}

pub(crate) type AffineRows = Vec<(Vec<ScalarLit>, ScalarLit)>;

pub(crate) struct Reachable1ParamQuery<'a> {
    pub(crate) snap: &'a IrSnapshot,
    pub(crate) snap_id: &'a str,
    pub(crate) inv: &'a IrInvariant,
    pub(crate) root_id: &'a str,
    pub(crate) info: &'a InvSupportInfo,
    pub(crate) overlay: Option<&'a SnapshotOverlay>,
    pub(crate) ref_graph: &'a SnapshotRefGraph,
    pub(crate) varying_coords: &'a BTreeSet<String>,
    pub(crate) coord_domains: &'a BTreeMap<String, BTreeSet<ScalarLit>>,
}

impl<'a> RevisionConstraintLowerer<'a> {
    pub(crate) fn precompute_1param_ref_graph(
        &self,
        snap: &IrSnapshot,
        inv: &IrInvariant,
        base_overlay: Option<&SnapshotOverlay>,
    ) -> SnapshotRefGraph {
        let mut ref_graph = SnapshotRefGraph::build(snap, base_overlay);
        let root_types: BTreeSet<String> = snap
            .subjects
            .values()
            .filter(|subj| subject_matches_inv(subj, inv))
            .map(|subj| subj.type_qname.clone())
            .collect();
        ref_graph.precompute_for_root_types(snap, root_types);
        ref_graph
    }

    pub(crate) fn collect_1param_reachable_ids(
        &self,
        q: Reachable1ParamQuery<'_>,
    ) -> archsig_eval::EvalResult<Vec<String>> {
        collect_subjects_for_1param_inv(&SubjectCollectCtx {
            ir: self.ir,
            control: self.control,
            snap: q.snap,
            snap_id: q.snap_id,
            inv: q.inv,
            root_id: q.root_id,
            info: q.info,
            overlay: q.overlay,
            ref_graph: Some(q.ref_graph),
            varying_coords: q.varying_coords,
            coord_domains: q.coord_domains,
            field_types: self.field_types,
            dep_mode: self.dep_mode,
        })
    }

    /// 1 引数スカラー不変条件がアフィン線形等式群へ低下可能なら `(coeffs, rhs)` 行列を返す。
    pub(crate) fn try_lower_1param_subject_affine_rows(
        &self,
        snap_id: &str,
        inv: &IrInvariant,
        inv_info: &InvSupportInfo,
        subj: &IrSubject,
        field_to_var: &[(String, String)],
        var_names: &[String],
    ) -> Result<Option<AffineRows>, PolyLowerError> {
        if self.dep_mode == DepAnalysisMode::NaiveOracle
            || inv.when_expr.is_some()
            || !inv.scalar_params.is_empty()
            || inv.entity_params.len() != 1
            || inv_info.has_quant
            || inv_info
                .support_fields
                .iter()
                .any(|(ent, _)| !entity_matches_qname(&subj.type_qname, ent))
        {
            return Ok(None);
        }
        let (param_name, _) = &inv.entity_params[0];
        let mut field_vars = BTreeMap::new();
        for (fname, var_name) in field_to_var {
            field_vars.insert(
                (param_name.clone(), fname.clone()),
                PolyExpr::StateVar(var_name.clone()),
            );
        }
        let mut entity_params = BTreeSet::new();
        entity_params.insert(param_name.clone());
        let env = PolyLowerEnv {
            ir: self.ir,
            snapshot_id: Some(snap_id),
            domain: self.domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params,
            field_vars,
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };
        let eqs = formula_to_poly_equations(&inv.body, &env)?;
        if eqs.is_empty() {
            return Ok(None);
        }
        let mut rows = Vec::with_capacity(eqs.len());
        for poly in &eqs {
            let (coeffs, rhs) =
                crate::shigure_bridge::run_shigure_guarded(self.ir, self.control, || {
                    poly_to_affine_row(poly, var_names, self.domain)
                })
                .map_err(|e| match e {
                    EvalError::Interrupted { signal, detail } => {
                        PolyLowerError::Cancelled { signal, detail }
                    }
                    EvalError::Undetermined {
                        code: UndeterminedCode::ResourceLimitExceeded,
                        limit_info: Some(info),
                        detail,
                        ..
                    } => PolyLowerError::resource_limit(info, detail),
                    other => PolyLowerError::NonPolynomial(other.to_string()),
                })??;
            rows.push((coeffs, rhs));
        }
        Ok(Some(rows))
    }

    pub(crate) fn build_scalar_cartesian_product(
        &self,
        per_coord_vals: &[Vec<ScalarLit>],
        limit_label: &str,
    ) -> archsig_eval::EvalResult<Result<Vec<Vec<ScalarLit>>, RevisionStopInfo>> {
        let mut prod = 1usize;
        for vals in per_coord_vals {
            prod = prod.saturating_mul(vals.len().max(1));
            if prod > self.ir.limits.max_enum_points {
                return Ok(Err(RevisionStopInfo {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    limit_info: Some(ResourceLimitInfo::new(
                        "max_enum_points",
                        self.ir.limits.max_enum_points as u64,
                        prod as u64,
                    )),
                    missing_slots: BTreeSet::new(),
                    detail: format!(
                        "{limit_label} finite constraint enumeration exceeds max_enum_points ({})",
                        self.ir.limits.max_enum_points
                    ),
                }));
            }
        }
        let mut tuples: Vec<Vec<ScalarLit>> = vec![Vec::new()];
        for vals in per_coord_vals {
            self.control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(|sig| EvalError::interrupted(sig, "revision enumeration cancelled"))?;
            let mut next = Vec::with_capacity(tuples.len().saturating_mul(vals.len().max(1)));
            for base in &tuples {
                for v in vals {
                    let mut row = base.clone();
                    row.push(v.clone());
                    next.push(row);
                }
            }
            tuples = next;
        }
        Ok(Ok(tuples))
    }

    pub(crate) fn eval_allowed_tuples(
        &self,
        spec: &AllowedTupleEvalSpec<'_>,
        missing_slots_out: &mut BTreeSet<SlotKey>,
    ) -> archsig_eval::EvalResult<Result<Option<AllowedTupleEvalResult>, RevisionStopInfo>> {
        let tuples =
            match self.build_scalar_cartesian_product(spec.per_coord_vals, spec.limit_label)? {
                Ok(t) => t,
                Err(stop) => return Ok(Err(stop)),
            };

        let mut valid_tuples = Vec::new();
        let mut hit_missing = false;
        for tup in tuples {
            let mut overlay = spec
                .base_overlay
                .cloned()
                .unwrap_or_else(|| SnapshotOverlay::for_snapshot(spec.snap_id));
            overlay.snapshot_id = Some(spec.snap_id.to_owned());
            for ((_, subj_id, fname), lit) in spec.related_coords.iter().zip(&tup) {
                let coord = format!("{subj_id}.{fname}");
                let ty = self
                    .field_types
                    .get(&coord)
                    .cloned()
                    .unwrap_or(ResolvedType::Z);
                let val = if matches!(ty, ResolvedType::Text) {
                    let codec = self
                        .text_codecs
                        .and_then(|m| m.get(&coord))
                        .ok_or_else(|| {
                            EvalError::Ir(format!("missing text codec for triage coord `{coord}`"))
                        })?;
                    let idx_int = match lit {
                        ScalarLit::Z(n) => n.clone(),
                        ScalarLit::Q { num, den } if *den == num_bigint::BigInt::from(1) => {
                            num.clone()
                        }
                        ScalarLit::Fp { value, .. } => num_bigint::BigInt::from(value.clone()),
                        _ => {
                            return Err(EvalError::Ir(format!(
                                "non-integer text codec index for `{coord}`"
                            )));
                        }
                    };
                    let idx: usize = idx_int.try_into().map_err(|_| {
                        EvalError::Ir(format!("out-of-range text codec index for `{coord}`"))
                    })?;
                    let text = codec.get(idx).ok_or_else(|| {
                        EvalError::Ir(format!(
                            "text codec index {idx} out of bounds for `{coord}`"
                        ))
                    })?;
                    archsig_ir::model::IrValue::Str(text.clone())
                } else {
                    scalar_to_ir_value_in_ir(self.ir, lit, &ty)?
                };
                if spec.insert_as_opt {
                    overlay.insert_opt((subj_id.clone(), fname.clone()), Some(val));
                } else {
                    overlay.insert_known((subj_id.clone(), fname.clone()), val);
                }
            }
            let opts = VerifyEvalOptions {
                snapshot: Some(spec.snap_id.to_owned()),
                targets: vec![spec.inv.qname.clone()],
                bindings: spec.bindings.clone(),
                overlay: Some(overlay),
                excluded_subjects: None,
            };
            let outcomes = evaluate_invariants(self.ir, &opts, Some(self.control))?;
            if let Some(first) = outcomes.first() {
                match &first.status {
                    InvariantStatus::Established { .. } => valid_tuples.push(tup),
                    InvariantStatus::Refuted { .. } => {}
                    InvariantStatus::Undetermined {
                        code,
                        limit_info,
                        missing_slots: ms,
                        detail,
                        ..
                    } => match &spec.missing_policy {
                        MissingTuplePolicy::KeepAndReportMissing {
                            known_expandable_coords,
                            related_coord_set,
                        } => {
                            if *code == UndeterminedCode::UnobservedDependency || !ms.is_empty() {
                                let has_expandable = ms.iter().any(|sk| {
                                    sk.snapshot == spec.snap_id && {
                                        let c = format!("{}.{}", sk.subject, sk.field);
                                        !related_coord_set.contains(&c)
                                            && known_expandable_coords.contains(&c)
                                    }
                                });
                                if has_expandable {
                                    return Ok(Ok(Some(AllowedTupleEvalResult {
                                        valid_tuples: Vec::new(),
                                        hit_missing: false,
                                        expandable_missing: ms.clone(),
                                    })));
                                }
                                if ms.is_empty() {
                                    return Ok(Err(RevisionStopInfo {
                                        code: *code,
                                        limit_info: limit_info.clone(),
                                        missing_slots: BTreeSet::new(),
                                        detail: detail.clone(),
                                    }));
                                }
                                hit_missing = true;
                                missing_slots_out.extend(ms.iter().cloned());
                                valid_tuples.push(tup);
                            } else {
                                return Ok(Err(RevisionStopInfo {
                                    code: *code,
                                    limit_info: limit_info.clone(),
                                    missing_slots: ms.clone(),
                                    detail: detail.clone(),
                                }));
                            }
                        }
                        MissingTuplePolicy::SkipMissing => {
                            if *code == UndeterminedCode::UnobservedDependency || !ms.is_empty() {
                                continue;
                            }
                            if spec.suppress_other_undetermined {
                                return Ok(Ok(None));
                            }
                            return Ok(Err(RevisionStopInfo {
                                code: *code,
                                limit_info: limit_info.clone(),
                                missing_slots: ms.clone(),
                                detail: detail.clone(),
                            }));
                        }
                    },
                }
            }
        }
        Ok(Ok(Some(AllowedTupleEvalResult {
            valid_tuples,
            hit_missing,
            expandable_missing: BTreeSet::new(),
        })))
    }
}
