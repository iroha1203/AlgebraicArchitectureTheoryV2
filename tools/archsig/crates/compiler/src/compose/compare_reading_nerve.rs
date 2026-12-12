//! `compose --compare-reading` 用 Čech 神経構成・対応写像・Law 整合検査ヘルパ。

use crate::poly_lower::{PolyLowerEnv, formula_to_poly_equations};
use crate::shigure_bridge::run_shigure_guarded;
use archsig_common::control::{Control, Signal};
use archsig_eval::EvalError;
use archsig_eval::expr::{EvalCtx, eval_guarded_formula};
use archsig_eval::value_ops::{EvalTrace, EvalVal, SlotKey};
use archsig_ir::{
    IrCorrClause, IrCorrespondence, IrError, IrInvariant, IrSnapshot, IrValue, ResourceLimitInfo,
    TypedExprKind, UndeterminedCode, UnifiedIr,
};
use archsig_shigure::algebra::ideal_compare::{
    AffineSpacePair, SpaceDiffKind, SpaceEquivOutcome, compare_affine_field_spaces,
    compare_affine_z_spaces, compare_nonlinear_field_ideals, compare_nonlinear_z_sets_equivalent,
};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder, try_affine_rows};
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::algebra::{ExprBindings, FieldCoeff};
use archsig_shigure::ir::atlas::GraphEdgeSpec;
use archsig_shigure::ir::diagnostics::{
    ChartSupportSpec, NerveEdgeSpec, NerveFaceSpec, SupportedNerveSpec,
};
use archsig_shigure::ir::int_obs::IntObsComplexSpec;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Display;

pub(crate) struct ReadingGraphs {
    pub(crate) fine_verts: Vec<String>,
    pub(crate) fine_edges: Vec<GraphEdgeSpec>,
    pub(crate) coarse_verts: Vec<String>,
    pub(crate) coarse_sources: Vec<String>,
    pub(crate) reading_pairs: Vec<(String, String)>,
    pub(crate) chart_map: BTreeMap<String, String>,
    pub(crate) nerve_edge_map: Vec<(String, Option<String>)>,
    pub(crate) nerve_face_map: Vec<(String, Option<String>)>,
}

pub(crate) enum LawComparisonOutcome {
    Compatible {
        law_names: Vec<String>,
        per_law_values: Vec<(String, Vec<(String, ScalarLit)>)>,
    },
    Incompatible {
        detail: String,
        witness: BTreeMap<String, String>,
    },
    Interrupted(Signal, String),
    Undet {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
        slots: BTreeSet<SlotKey>,
    },
    Unsupported(String),
}

pub(crate) fn build_module_nerve(
    ir: &UnifiedIr,
    module_name: &str,
    invs: &[&IrInvariant],
    prefix: &str,
    control: &archsig_common::control::Control,
) -> Result<SupportedNerveSpec, IrError> {
    use archsig_common::control::Checkpoint;
    use archsig_ir::{MAX_CECH_SIMPLICES, ResourceLimitInfo};

    control
        .checkpoint(Checkpoint::FiniteIteration)
        .map_err(|sig| IrError::interrupted(sig, "module nerve construction interrupted"))?;

    let mut charts = Vec::new();
    let mod_exposes: Vec<_> = ir
        .visibility_cover
        .exposes
        .values()
        .filter(|e| e.module == module_name || e.qname == module_name)
        .collect();
    for (ei, ex) in mod_exposes.iter().enumerate() {
        let mut sup: Vec<String> = ex
            .reads_fields
            .iter()
            .map(|(t, f)| format!("{t}.{f}"))
            .collect();
        if sup.is_empty() {
            sup.push(format!("{prefix}_slot_{ei}"));
        }
        charts.push(ChartSupportSpec {
            name: ex.name.clone(),
            support: sup,
        });
    }
    if charts.is_empty() {
        let mut seen_supports: BTreeSet<Vec<String>> = BTreeSet::new();
        for (ii, inv) in invs.iter().enumerate() {
            let mut sup: Vec<String> = inv
                .support_fields
                .iter()
                .map(|(t, f)| format!("{t}.{f}"))
                .collect();
            if sup.is_empty() {
                sup.push(format!("{prefix}_inv_{ii}"));
            }
            if seen_supports.insert(sup.clone()) {
                charts.push(ChartSupportSpec {
                    name: inv.name.clone(),
                    support: sup,
                });
            }
        }
    }
    if charts.is_empty() {
        charts.push(ChartSupportSpec {
            name: format!("{prefix}_chart_0"),
            support: vec![format!("{prefix}_slot_0")],
        });
    }

    let chart_sets: Vec<BTreeSet<&str>> = charts
        .iter()
        .map(|c| c.support.iter().map(String::as_str).collect())
        .collect();
    let mut slot_to_charts: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (idx, set) in chart_sets.iter().enumerate() {
        for &slot in set {
            slot_to_charts.entry(slot).or_default().push(idx);
        }
    }
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); charts.len()];
    let mut unique_edges: usize = 0;
    let mut ticks: usize = 0;
    for idxs in slot_to_charts.values() {
        for (p, &i) in idxs.iter().enumerate() {
            for &j in &idxs[(p + 1)..] {
                if ticks.is_multiple_of(256) {
                    control
                        .checkpoint(Checkpoint::FiniteIteration)
                        .map_err(|sig| {
                            IrError::interrupted(sig, "module nerve construction interrupted")
                        })?;
                }
                ticks += 1;
                if adj[i].insert(j) {
                    unique_edges += 1;
                    if unique_edges > MAX_CECH_SIMPLICES {
                        return Err(IrError::resource_limit_exceeded(
                            ResourceLimitInfo::new(
                                "max_cech_simplices",
                                MAX_CECH_SIMPLICES as u64,
                                unique_edges as u64,
                            ),
                            format!(
                                "module nerve simplex count exceeds maximum ({MAX_CECH_SIMPLICES})"
                            ),
                        ));
                    }
                }
            }
        }
    }

    let mut edges = Vec::with_capacity(unique_edges);
    let mut edge_lookup: BTreeMap<(usize, usize), String> = BTreeMap::new();
    for i in 0..charts.len() {
        for &j in &adj[i] {
            let ename = format!("e_{i}_{j}");
            edge_lookup.insert((i, j), ename.clone());
            edges.push(NerveEdgeSpec {
                name: ename,
                left: charts[i].name.clone(),
                right: charts[j].name.clone(),
            });
        }
    }

    let mut faces = Vec::new();
    for i in 0..charts.len() {
        for &j in &adj[i] {
            for &k in adj[i].intersection(&adj[j]) {
                if ticks.is_multiple_of(256) {
                    control
                        .checkpoint(Checkpoint::FiniteIteration)
                        .map_err(|sig| {
                            IrError::interrupted(sig, "module nerve construction interrupted")
                        })?;
                }
                ticks += 1;
                if let (Some(e0), Some(e1), Some(e2)) = (
                    edge_lookup.get(&(i, j)),
                    edge_lookup.get(&(i, k)),
                    edge_lookup.get(&(j, k)),
                ) {
                    let common_ij: BTreeSet<&str> = chart_sets[i]
                        .intersection(&chart_sets[j])
                        .copied()
                        .collect();
                    if !common_ij.is_disjoint(&chart_sets[k]) {
                        let total = edges.len() + faces.len() + 1;
                        if total > MAX_CECH_SIMPLICES {
                            return Err(IrError::resource_limit_exceeded(
                                ResourceLimitInfo::new(
                                    "max_cech_simplices",
                                    MAX_CECH_SIMPLICES as u64,
                                    total as u64,
                                ),
                                format!(
                                    "module nerve simplex count exceeds maximum ({MAX_CECH_SIMPLICES})"
                                ),
                            ));
                        }
                        faces.push(NerveFaceSpec {
                            name: format!("f_{i}_{j}_{k}"),
                            e0: e0.clone(),
                            e1: e1.clone(),
                            e2: e2.clone(),
                        });
                    }
                }
            }
        }
    }

    Ok(SupportedNerveSpec {
        charts,
        edges,
        faces,
    })
}

pub(crate) fn build_nerve_graph_edges(nerve: &SupportedNerveSpec) -> Vec<GraphEdgeSpec> {
    let mut edges = Vec::new();
    let mut seen_pairs = BTreeSet::new();
    for ne in &nerve.edges {
        if ne.left != ne.right && seen_pairs.insert((ne.left.clone(), ne.right.clone())) {
            edges.push(GraphEdgeSpec {
                name: ne.name.clone(),
                from: ne.left.clone(),
                to: ne.right.clone(),
                offset: PolyExpr::Const(ScalarLit::int(0)),
            });
        }
    }
    edges
}

pub(crate) fn is_graph_connected(verts: &[String], edges: &[GraphEdgeSpec]) -> bool {
    if verts.len() <= 1 {
        return true;
    }
    let mut adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for e in edges {
        adj.entry(e.from.as_str()).or_default().push(e.to.as_str());
        adj.entry(e.to.as_str()).or_default().push(e.from.as_str());
    }
    let mut visited: BTreeSet<&str> = BTreeSet::new();
    let mut queue = VecDeque::new();
    visited.insert(verts[0].as_str());
    queue.push_back(verts[0].as_str());
    while let Some(u) = queue.pop_front() {
        if let Some(neighbors) = adj.get(u) {
            for &v in neighbors {
                if visited.insert(v) {
                    queue.push_back(v);
                }
            }
        }
    }
    visited.len() == verts.len()
}

pub(crate) fn build_reading_graphs_and_maps(
    fine_nerve: &SupportedNerveSpec,
    coarse_nerve: &SupportedNerveSpec,
    corrs: &[&IrCorrespondence],
) -> Result<ReadingGraphs, String> {
    let fine_verts: Vec<String> = fine_nerve.charts.iter().map(|c| c.name.clone()).collect();
    let coarse_verts: Vec<String> = coarse_nerve.charts.iter().map(|c| c.name.clone()).collect();
    let fine_edges = build_nerve_graph_edges(fine_nerve);

    let fine_sources: BTreeSet<String> = fine_nerve
        .charts
        .iter()
        .flat_map(|c| c.support.iter().cloned())
        .collect();
    let coarse_sources: BTreeSet<String> = coarse_nerve
        .charts
        .iter()
        .flat_map(|c| c.support.iter().cloned())
        .collect();

    // 明示的 correspondence map から細スロット -> 粗スロット写像を構成（余り算フォールバックなし）
    let mut field_map: BTreeMap<String, String> = BTreeMap::new();
    for c in corrs {
        let lp_tq = c
            .params
            .first()
            .and_then(|(_, t)| t.target_qname())
            .map(ToOwned::to_owned);
        let rp_tq = c
            .params
            .get(1)
            .and_then(|(_, t)| t.target_qname())
            .map(ToOwned::to_owned);
        let lp_name = c.left_params.first().map(|(n, _)| n.as_str());
        let rp_name = c.right_params.first().map(|(n, _)| n.as_str());
        for cl in &c.clauses {
            if let IrCorrClause::Map { left, right } = cl
                && let (
                    TypedExprKind::FieldAccess {
                        target: lt,
                        field: lf,
                        ..
                    },
                    TypedExprKind::FieldAccess {
                        target: rt,
                        field: rf,
                        ..
                    },
                ) = (&left.kind, &right.kind)
                && let (TypedExprKind::Var(ln), TypedExprKind::Var(rn)) = (&lt.kind, &rt.kind)
                && Some(ln.as_str()) == lp_name
                && Some(rn.as_str()) == rp_name
                && let (Some(ltq), Some(rtq)) = (&lp_tq, &rp_tq)
            {
                field_map.insert(format!("{ltq}.{lf}"), format!("{rtq}.{rf}"));
            }
        }
    }

    let all_sources: BTreeSet<String> = fine_sources.union(&coarse_sources).cloned().collect();
    let mut reading_pairs = Vec::with_capacity(all_sources.len());
    let mut reading_map: BTreeMap<String, String> = BTreeMap::new();
    for s in &all_sources {
        let tgt = if let Some(explicit) = field_map.get(s) {
            if !coarse_sources.contains(explicit) {
                return Err(format!(
                    "correspondence maps `{s}` -> `{explicit}`, which is absent from coarse nerve"
                ));
            }
            explicit.clone()
        } else if coarse_sources.contains(s) {
            s.clone()
        } else {
            return Err(format!(
                "fine source `{s}` has no correspondence or identity map into coarse nerve"
            ));
        };
        reading_map.insert(s.clone(), tgt.clone());
        reading_pairs.push((s.clone(), tgt));
    }

    let mapped_targets: BTreeSet<&str> = reading_map.values().map(String::as_str).collect();
    if mapped_targets.len() != coarse_sources.len() {
        return Err("reading map is not surjective onto all coarse nerve supports".to_owned());
    }

    // Fine chart -> Coarse chart（支持集合の像を被覆する粗チャートを一意に選択）
    let mut chart_map = BTreeMap::new();
    for fc in &fine_nerve.charts {
        let mapped_sup: BTreeSet<&str> = fc
            .support
            .iter()
            .filter_map(|s| reading_map.get(s).map(String::as_str))
            .collect();
        let matching: Vec<&ChartSupportSpec> = coarse_nerve
            .charts
            .iter()
            .filter(|cc| {
                let cs: BTreeSet<&str> = cc.support.iter().map(String::as_str).collect();
                mapped_sup.iter().all(|x| cs.contains(x))
            })
            .collect();
        let chosen = matching
            .iter()
            .find(|cc| cc.name == fc.name)
            .or_else(|| matching.iter().min_by_key(|cc| cc.support.len()))
            .ok_or_else(|| {
                format!(
                    "fine chart `{}` support [{}] has no covering coarse chart",
                    fc.name,
                    mapped_sup.iter().copied().collect::<Vec<_>>().join(", ")
                )
            })?;
        chart_map.insert(fc.name.clone(), chosen.name.clone());
    }

    let coarse_edge_lookup: BTreeMap<(String, String), String> = coarse_nerve
        .edges
        .iter()
        .flat_map(|ce| {
            [
                ((ce.left.clone(), ce.right.clone()), ce.name.clone()),
                ((ce.right.clone(), ce.left.clone()), ce.name.clone()),
            ]
        })
        .collect();
    let mut nerve_edge_map = Vec::with_capacity(fine_nerve.edges.len());
    for fe in &fine_nerve.edges {
        let cl = &chart_map[&fe.left];
        let cr = &chart_map[&fe.right];
        if cl == cr {
            nerve_edge_map.push((fe.name.clone(), None));
        } else if let Some(ce) = coarse_edge_lookup.get(&(cl.clone(), cr.clone())) {
            nerve_edge_map.push((fe.name.clone(), Some(ce.clone())));
        } else {
            return Err(format!(
                "fine nerve edge `{}` ({cl} - {cr}) has no corresponding coarse edge",
                fe.name
            ));
        }
    }

    let edge_map_lookup: BTreeMap<&str, Option<&str>> = nerve_edge_map
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_deref()))
        .collect();
    let mut nerve_face_map = Vec::with_capacity(fine_nerve.faces.len());
    for ff in &fine_nerve.faces {
        let mapped = match (
            edge_map_lookup.get(ff.e0.as_str()).copied().flatten(),
            edge_map_lookup.get(ff.e1.as_str()).copied().flatten(),
            edge_map_lookup.get(ff.e2.as_str()).copied().flatten(),
        ) {
            (Some(c0), Some(c1), Some(c2)) => coarse_nerve
                .faces
                .iter()
                .find(|cf| {
                    let fs = BTreeSet::from([cf.e0.as_str(), cf.e1.as_str(), cf.e2.as_str()]);
                    fs == BTreeSet::from([c0, c1, c2])
                })
                .map(|cf| cf.name.clone()),
            _ => None,
        };
        nerve_face_map.push((ff.name.clone(), mapped));
    }

    Ok(ReadingGraphs {
        fine_verts,
        fine_edges,
        coarse_verts,
        coarse_sources: coarse_sources.into_iter().collect(),
        reading_pairs,
        chart_map,
        nerve_edge_map,
        nerve_face_map,
    })
}

pub(crate) fn build_complex_spec(name: &str, nerve: &SupportedNerveSpec) -> IntObsComplexSpec {
    let dim0 = nerve.charts.len().max(1);
    if nerve.edges.is_empty() {
        return IntObsComplexSpec {
            name: name.to_owned(),
            dims: vec![dim0],
            diffs: BTreeMap::new(),
        };
    }
    let chart_idx: BTreeMap<&str, usize> = nerve
        .charts
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.as_str(), i))
        .collect();
    let mut d0 = Vec::with_capacity(nerve.edges.len());
    for e in &nerve.edges {
        let mut row = vec![ScalarLit::int(0); dim0];
        if let Some(&il) = chart_idx.get(e.left.as_str()) {
            row[il] = ScalarLit::int(-1);
        }
        if let Some(&ir_i) = chart_idx.get(e.right.as_str()) {
            row[ir_i] = ScalarLit::int(1);
        }
        d0.push(row);
    }
    IntObsComplexSpec {
        name: name.to_owned(),
        dims: vec![dim0, nerve.edges.len()],
        diffs: BTreeMap::from([(0usize, d0)]),
    }
}

pub(crate) fn check_law_compatibility_and_readouts(
    ir: &UnifiedIr,
    coarse_invs: &[&IrInvariant],
    fine_invs: &[&IrInvariant],
    reading_pairs: &[(String, String)],
    base_domain: &CoeffDomain,
    snap_opt: Option<&IrSnapshot>,
    control: &archsig_common::control::Control,
) -> LawComparisonOutcome {
    let reading_map: BTreeMap<&str, &str> = reading_pairs
        .iter()
        .map(|(s, t)| (s.as_str(), t.as_str()))
        .collect();
    let all_sources: Vec<String> = reading_pairs.iter().map(|(s, _)| s.clone()).collect();

    // 粗/細それぞれの必須不変条件を統一座標（粗スロット名）に多項式低下し整合性を検証
    let mut var_order_vec = Vec::new();
    let default_snap = snap_opt.map(|s| s.id.as_str());
    let lower_group = |invs: &[&IrInvariant],
                       vars_out: &mut Vec<String>|
     -> Result<Vec<(String, PolyExpr)>, LawComparisonOutcome> {
        let mut out = Vec::new();
        for inv in invs {
            if inv.when_expr.is_some() {
                return Err(LawComparisonOutcome::Unsupported(format!(
                    "compare-reading does not support conditional `when` guard on invariant `{}`",
                    inv.qname
                )));
            }
            if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
                return Err(LawComparisonOutcome::Unsupported(format!(
                    "compare-reading invariant `{}` must bind 1 entity param and 0 scalar params",
                    inv.qname
                )));
            }
            let (ep, ety) = &inv.entity_params[0];
            let tq = ety.target_qname().ok_or_else(|| {
                LawComparisonOutcome::Unsupported(format!(
                    "invariant `{}` has non-entity param `{ep}`",
                    inv.qname
                ))
            })?;
            let ent = ir.object_model.entities.get(tq).ok_or_else(|| {
                LawComparisonOutcome::Unsupported(format!(
                    "unknown entity `{tq}` in invariant `{}`",
                    inv.qname
                ))
            })?;
            let mut fvars = BTreeMap::new();
            for f in &ent.fields {
                let full = format!("{tq}.{}", f.name);
                let canon_slot = reading_map.get(full.as_str()).copied().unwrap_or(&full);
                let vname = format!("v_{}", canon_slot.replace(['.', '-', ':', ' '], "_"));
                if !vars_out.contains(&vname) {
                    vars_out.push(vname.clone());
                }
                fvars.insert((ep.clone(), f.name.clone()), PolyExpr::state(&vname));
            }
            let penv = PolyLowerEnv {
                ir,
                snapshot_id: None,
                domain: base_domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: BTreeSet::from([ep.clone()]),
                field_vars: fvars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            let polys = formula_to_poly_equations(&inv.body, &penv)
                .map_err(|e| poly_lower_err_to_law_outcome(&inv.qname, default_snap, e))?;
            for pe in polys {
                out.push((inv.name.clone(), pe));
            }
        }
        Ok(out)
    };

    let coarse_polys = match lower_group(coarse_invs, &mut var_order_vec) {
        Ok(v) => v,
        Err(outcome) => return outcome,
    };
    let fine_polys = match lower_group(fine_invs, &mut var_order_vec) {
        Ok(v) => v,
        Err(outcome) => return outcome,
    };

    if var_order_vec.is_empty() {
        var_order_vec.push("_c0".to_owned());
    }
    let (var_order, bindings) = match ExprBindings::from_slices(&var_order_vec, &[], &[]) {
        Ok(b) => b,
        Err(e) => return LawComparisonOutcome::Unsupported(e.to_string()),
    };
    let n = var_order_vec.len();

    let compat_err = match base_domain {
        CoeffDomain::Fp(p) => {
            let (zero_fp, cp, fp) = match run_nerve_guarded(ir, control, || {
                let z = FpElem::try_zero(p.clone())?;
                let cp: Vec<Poly<FpElem>> = coarse_polys
                    .iter()
                    .map(|(_, pe)| Poly::from_expr_fp(pe, &bindings, p))
                    .collect::<Result<_, _>>()?;
                let fp: Vec<Poly<FpElem>> = fine_polys
                    .iter()
                    .map(|(_, pe)| Poly::from_expr_fp(pe, &bindings, p))
                    .collect::<Result<_, _>>()?;
                Ok((z, cp, fp))
            }) {
                Ok(v) => v,
                Err(outcome) => return outcome,
            };
            if let (Some((cm, cr)), Some((fm, fr))) =
                (try_affine_rows(&cp, n), try_affine_rows(&fp, n))
            {
                let pair = AffineSpacePair {
                    coarse_matrix: &cm,
                    coarse_rhs: &cr,
                    fine_matrix: &fm,
                    fine_rhs: &fr,
                    num_vars: n,
                };
                match run_nerve_guarded(ir, control, || {
                    compare_affine_field_spaces(&pair, &zero_fp)
                }) {
                    Ok(out) => space_outcome_to_law_outcome(out, &var_order_vec, false),
                    Err(outcome) => Some(outcome),
                }
            } else {
                compare_nonlinear_field_outcome(ir, &cp, &fp, &var_order, &zero_fp, control)
            }
        }
        CoeffDomain::Q => {
            let zero_q = Rat::from_int(BigInt::from(0));
            let (cp, fp) = match run_nerve_guarded(ir, control, || {
                let cp: Vec<Poly<Rat>> = coarse_polys
                    .iter()
                    .map(|(_, pe)| Poly::from_expr_q(pe, &bindings))
                    .collect::<Result<_, _>>()?;
                let fp: Vec<Poly<Rat>> = fine_polys
                    .iter()
                    .map(|(_, pe)| Poly::from_expr_q(pe, &bindings))
                    .collect::<Result<_, _>>()?;
                Ok((cp, fp))
            }) {
                Ok(v) => v,
                Err(outcome) => return outcome,
            };
            if let (Some((cm, cr)), Some((fm, fr))) =
                (try_affine_rows(&cp, n), try_affine_rows(&fp, n))
            {
                let pair = AffineSpacePair {
                    coarse_matrix: &cm,
                    coarse_rhs: &cr,
                    fine_matrix: &fm,
                    fine_rhs: &fr,
                    num_vars: n,
                };
                match run_nerve_guarded(ir, control, || compare_affine_field_spaces(&pair, &zero_q))
                {
                    Ok(out) => space_outcome_to_law_outcome(out, &var_order_vec, false),
                    Err(outcome) => Some(outcome),
                }
            } else {
                compare_nonlinear_field_outcome(ir, &cp, &fp, &var_order, &zero_q, control)
            }
        }
        CoeffDomain::Z => {
            let _zero_z = BigInt::zero();
            let (cz, fz) = match run_nerve_guarded(ir, control, || {
                let cz: Vec<Poly<BigInt>> = coarse_polys
                    .iter()
                    .map(|(_, pe)| Poly::from_expr_z(pe, &bindings))
                    .collect::<Result<_, _>>()?;
                let fz: Vec<Poly<BigInt>> = fine_polys
                    .iter()
                    .map(|(_, pe)| Poly::from_expr_z(pe, &bindings))
                    .collect::<Result<_, _>>()?;
                Ok((cz, fz))
            }) {
                Ok(v) => v,
                Err(outcome) => return outcome,
            };
            if let (Some((cm, cr)), Some((fm, fr))) =
                (try_affine_rows(&cz, n), try_affine_rows(&fz, n))
            {
                let pair = AffineSpacePair {
                    coarse_matrix: &cm,
                    coarse_rhs: &cr,
                    fine_matrix: &fm,
                    fine_rhs: &fr,
                    num_vars: n,
                };
                match run_nerve_guarded(ir, control, || compare_affine_z_spaces(&pair)) {
                    Ok(out) => space_outcome_to_law_outcome(out, &var_order_vec, true),
                    Err(outcome) => Some(outcome),
                }
            } else if compare_nonlinear_z_sets_equivalent(&cz, &fz) {
                None
            } else {
                Some(LawComparisonOutcome::Unsupported(
                    "nonlinear integer polynomial ideal equivalence is outside decidable Z scope"
                        .to_owned(),
                ))
            }
        }
    };
    if let Some(outcome) = compat_err {
        return outcome;
    }

    let mut per_law_values = Vec::new();
    let mut law_names = Vec::new();
    for inv in fine_invs {
        if law_names.contains(&inv.name) {
            continue;
        }
        law_names.push(inv.name.clone());
        let v_int = if let Some(snap) = snap_opt {
            match eval_inv_violation_on_snap(ir, snap, inv, control) {
                SnapViolation::Count(v) => v,
                SnapViolation::Interrupted(sig, detail) => {
                    return LawComparisonOutcome::Interrupted(sig, detail);
                }
                SnapViolation::Undet(code, limit_info, detail, slots) => {
                    return LawComparisonOutcome::Undet {
                        code,
                        limit_info,
                        detail,
                        slots,
                    };
                }
                SnapViolation::Err(msg) => return LawComparisonOutcome::Unsupported(msg),
            }
        } else {
            0
        };
        let sc = match scalar_for_domain(base_domain, v_int) {
            Ok(s) => s,
            Err(msg) => return LawComparisonOutcome::Unsupported(msg),
        };
        let vals = all_sources
            .iter()
            .map(|src| (src.clone(), sc.clone()))
            .collect();
        per_law_values.push((inv.name.clone(), vals));
    }

    if per_law_values.is_empty() {
        return LawComparisonOutcome::Unsupported(
            "no fine laws available for compare-reading readout".to_owned(),
        );
    }

    LawComparisonOutcome::Compatible {
        law_names,
        per_law_values,
    }
}

enum SnapViolation {
    Count(i64),
    Interrupted(Signal, String),
    Undet(
        UndeterminedCode,
        Option<ResourceLimitInfo>,
        String,
        BTreeSet<SlotKey>,
    ),
    Err(String),
}

fn eval_inv_violation_on_snap(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    inv: &IrInvariant,
    control: &archsig_common::control::Control,
) -> SnapViolation {
    let (ep, ety) = &inv.entity_params[0];
    let Some(tq) = ety.target_qname() else {
        return SnapViolation::Err(format!("non-entity param `{ep}` in `{}`", inv.qname));
    };
    let ectx = EvalCtx {
        ir,
        snapshot_id: &snap.id,
        overlay: None,
        post_overlay: None,
        control: Some(control),
        excluded_subjects: None,
    };
    for (sid, subj) in &snap.subjects {
        if subj.type_qname != tq {
            continue;
        }
        let env = BTreeMap::from([(
            ep.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: snap.id.clone(),
                subject: sid.clone(),
            }),
        )]);
        let mut tr = EvalTrace::default();
        match eval_guarded_formula(&ectx, inv.when_expr.as_ref(), &inv.body, &env, &mut tr) {
            Ok(EvalVal::Known(IrValue::Bool(true))) => {}
            Ok(EvalVal::Known(IrValue::Bool(false))) => return SnapViolation::Count(1),
            Ok(EvalVal::Unknown { missing_slots }) => {
                return SnapViolation::Undet(
                    UndeterminedCode::UnobservedDependency,
                    None,
                    format!(
                        "unobserved slot encountered evaluating `{}` on `{}.{sid}`",
                        inv.qname, snap.id
                    ),
                    missing_slots,
                );
            }
            Ok(other) => {
                return SnapViolation::Err(format!(
                    "unexpected evaluation value `{other:?}` in `{}`",
                    inv.qname
                ));
            }
            Err(EvalError::Interrupted { signal, detail }) => {
                return SnapViolation::Interrupted(signal, detail);
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                missing_slots,
                detail,
                ..
            }) => return SnapViolation::Undet(code, limit_info, detail, missing_slots),
            Err(e) => return SnapViolation::Err(e.to_string()),
        }
    }
    SnapViolation::Count(0)
}

pub(crate) fn scalar_for_domain(domain: &CoeffDomain, n: i64) -> Result<ScalarLit, String> {
    match domain {
        CoeffDomain::Z => Ok(ScalarLit::int(n)),
        CoeffDomain::Q => Ok(ScalarLit::Q {
            num: BigInt::from(n),
            den: BigInt::from(1),
        }),
        CoeffDomain::Fp(m) => ScalarLit::fp(BigInt::from(n), m.clone())
            .ok_or_else(|| format!("invalid finite-field modulus `{m}` (modulus must be >= 2)")),
    }
}

pub(crate) fn const_expr(domain: &CoeffDomain, n: i64) -> Result<PolyExpr, String> {
    scalar_for_domain(domain, n).map(PolyExpr::Const)
}

pub(crate) fn try_lit_to_i64(s: &ScalarLit) -> Option<i64> {
    match s {
        ScalarLit::Z(n) => i64::try_from(n).ok(),
        ScalarLit::Q { num, den } if den == &BigInt::from(1) => i64::try_from(num).ok(),
        _ => None,
    }
}

fn run_nerve_guarded<T>(
    ir: &UnifiedIr,
    control: &Control,
    f: impl FnOnce() -> Result<T, AlgebraError>,
) -> Result<T, LawComparisonOutcome> {
    match run_shigure_guarded(ir, control, f) {
        Ok(Ok(v)) => Ok(v),
        Ok(Err(AlgebraError::Cancelled { signal, detail }))
        | Err(EvalError::Interrupted { signal, detail }) => {
            Err(LawComparisonOutcome::Interrupted(signal, detail))
        }
        Ok(Err(AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        })) => Err(LawComparisonOutcome::Undet {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(ResourceLimitInfo::new(limit_name, limit, observed)),
            detail,
            slots: BTreeSet::new(),
        }),
        Ok(Err(e)) => Err(LawComparisonOutcome::Unsupported(e.to_string())),
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => Err(LawComparisonOutcome::Undet {
            code,
            limit_info,
            detail,
            slots: missing_slots,
        }),
        Err(e) => Err(LawComparisonOutcome::Unsupported(e.to_string())),
    }
}

fn space_outcome_to_law_outcome<C: Display>(
    out: SpaceEquivOutcome<C>,
    var_order_vec: &[String],
    is_z: bool,
) -> Option<LawComparisonOutcome> {
    let SpaceEquivOutcome::Differ { kind, witness } = out else {
        return None;
    };
    let wit_map = witness
        .map(|pt| {
            var_order_vec
                .iter()
                .zip(&pt)
                .map(|(vn, val)| (vn.clone(), val.to_string()))
                .collect()
        })
        .unwrap_or_default();
    let detail = match (kind, is_z) {
        (SpaceDiffKind::CoarseAndFineSpacesDiffer, true) => {
            "coarse and fine Z-affine required invariant solution sets differ under correspondence reading"
        }
        (SpaceDiffKind::CoarseAndFineSpacesDiffer, false) => {
            "coarse and fine required invariant solution spaces differ under correspondence reading"
        }
        (SpaceDiffKind::CoarseUnsatFineSat, true) => {
            "coarse required invariants are unsatisfiable over Z while fine invariants are satisfiable"
        }
        (SpaceDiffKind::CoarseUnsatFineSat, false) => {
            "coarse required invariants are unsatisfiable while fine invariants are satisfiable"
        }
        (SpaceDiffKind::CoarseSatFineUnsat, true) => {
            "fine required invariants are unsatisfiable over Z while coarse invariants are satisfiable"
        }
        (SpaceDiffKind::CoarseSatFineUnsat, false) => {
            "fine required invariants are unsatisfiable while coarse invariants are satisfiable"
        }
    }
    .to_owned();
    Some(LawComparisonOutcome::Incompatible {
        detail,
        witness: wit_map,
    })
}

fn compare_nonlinear_field_outcome<C: FieldCoeff>(
    ir: &UnifiedIr,
    cp: &[Poly<C>],
    fp: &[Poly<C>],
    var_order: &VarOrder,
    zero_coeff: &C,
    control: &Control,
) -> Option<LawComparisonOutcome> {
    let limits = &ir.limits;
    match run_nerve_guarded(ir, control, || {
        compare_nonlinear_field_ideals(cp, fp, var_order, zero_coeff, limits)
    }) {
        Ok(true) => None,
        Ok(false) => Some(LawComparisonOutcome::Unsupported(
            "nonlinear field ideals are not mutually equivalent without an explicit witness"
                .to_owned(),
        )),
        Err(LawComparisonOutcome::Unsupported(msg)) => Some(LawComparisonOutcome::Unsupported(
            format!("nonlinear ideal equivalence check exceeded bounds or failed: {msg}"),
        )),
        Err(other) => Some(other),
    }
}

fn poly_lower_err_to_law_outcome(
    inv_qname: &str,
    default_snap: Option<&str>,
    err: crate::poly_lower::PolyLowerError,
) -> LawComparisonOutcome {
    use crate::poly_lower::PolyLowerError;
    match err {
        PolyLowerError::Cancelled { signal, detail } => {
            LawComparisonOutcome::Interrupted(signal, detail)
        }
        PolyLowerError::ResourceLimitExceeded { info, detail } => LawComparisonOutcome::Undet {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(info),
            detail: format!("invariant `{inv_qname}` lowering failed: {detail}"),
            slots: BTreeSet::new(),
        },
        PolyLowerError::UnsupportedCoeffDomain(msg) => LawComparisonOutcome::Undet {
            code: UndeterminedCode::UnsupportedCoeffRing,
            limit_info: None,
            detail: format!("invariant `{inv_qname}` lowering failed: {msg}"),
            slots: BTreeSet::new(),
        },
        PolyLowerError::Unobserved(raw_slots) => {
            let detail = format!(
                "invariant `{inv_qname}` lowering failed: unobserved slot(s): {}",
                raw_slots.iter().cloned().collect::<Vec<_>>().join(", ")
            );
            LawComparisonOutcome::Undet {
                code: UndeterminedCode::UnobservedDependency,
                limit_info: None,
                detail,
                slots: crate::shigure_bridge::raw_slots_to_keys(default_snap, &raw_slots),
            }
        }
        other => LawComparisonOutcome::Unsupported(format!(
            "invariant `{inv_qname}` lowering failed: {}",
            other.message()
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly_lower::PolyLowerError;
    use archsig_ir::ResourceLimitInfo;

    #[test]
    fn poly_lower_err_to_law_outcome_preserves_cancelled_limit_ring_and_unobserved() {
        let cancel = poly_lower_err_to_law_outcome(
            "L.i",
            Some("s1"),
            PolyLowerError::Cancelled {
                signal: Signal::Timeout,
                detail: "timed out".to_owned(),
            },
        );
        assert!(matches!(
            cancel,
            LawComparisonOutcome::Interrupted(Signal::Timeout, ref d) if d == "timed out"
        ));

        let lim = poly_lower_err_to_law_outcome(
            "L.i",
            Some("s1"),
            PolyLowerError::resource_limit(ResourceLimitInfo::new("max_eval_steps", 2, 3), "limit"),
        );
        assert!(matches!(
            lim,
            LawComparisonOutcome::Undet {
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(ref info),
                ..
            } if info.limit_name == "max_eval_steps" && info.limit == 2 && info.observed == 3
        ));

        let ring = poly_lower_err_to_law_outcome(
            "L.i",
            Some("s1"),
            PolyLowerError::UnsupportedCoeffDomain("bad ring".to_owned()),
        );
        assert!(matches!(
            ring,
            LawComparisonOutcome::Undet {
                code: UndeterminedCode::UnsupportedCoeffRing,
                limit_info: None,
                ..
            }
        ));

        let unobs = poly_lower_err_to_law_outcome(
            "L.i",
            Some("s1"),
            PolyLowerError::Unobserved(BTreeSet::from(["e1.x".to_owned()])),
        );
        assert!(matches!(
            unobs,
            LawComparisonOutcome::Undet {
                code: UndeterminedCode::UnobservedDependency,
                ref slots,
                ..
            } if slots.contains(&SlotKey::from_display_field("s1", "e1", "x"))
        ));
    }

    #[test]
    fn try_lit_to_i64_and_scalar_for_domain_fail_closed_on_overflow_and_bad_modulus() {
        let big = BigInt::from(i64::MAX) + 1;
        assert_eq!(try_lit_to_i64(&ScalarLit::Z(big)), None);
        assert_eq!(try_lit_to_i64(&ScalarLit::int(42)), Some(42));
        assert_eq!(
            try_lit_to_i64(&ScalarLit::Q {
                num: BigInt::from(7),
                den: BigInt::from(1),
            }),
            Some(7)
        );
        assert_eq!(
            try_lit_to_i64(&ScalarLit::Q {
                num: BigInt::from(1),
                den: BigInt::from(2),
            }),
            None
        );
        assert_eq!(
            try_lit_to_i64(&ScalarLit::Fp {
                value: num_bigint::BigUint::from(3u32),
                modulus: num_bigint::BigUint::from(5u32),
            }),
            None
        );

        let bad_fp_one = CoeffDomain::Fp(num_bigint::BigUint::from(1u32));
        let bad_fp_zero = CoeffDomain::Fp(num_bigint::BigUint::from(0u32));
        assert!(scalar_for_domain(&bad_fp_one, 0).is_err());
        assert!(const_expr(&bad_fp_zero, 1).is_err());
        let good_fp = CoeffDomain::Fp(num_bigint::BigUint::from(5u32));
        assert!(scalar_for_domain(&good_fp, -1).is_ok());
    }
}
