//! `compose --compare-reading` 用 Čech 神経構成・対応写像・Law 整合検査ヘルパ。

use crate::poly_lower::{PolyLowerEnv, entity_or_arrow_qname, formula_to_poly_equations};
use archsig_common::control::Signal;
use archsig_eval::EvalError;
use archsig_eval::expr::{EvalCtx, eval_guarded_formula};
use archsig_eval::value_ops::{EvalTrace, EvalVal, SlotKey};
use archsig_ir::{IrCorrespondence, IrInvariant, IrSnapshot, IrValue, UndeterminedCode, UnifiedIr};
use archsig_lang::ast::expr::ExprKind;
use archsig_lang::ast::law::CorrClause;
use archsig_shigure::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use archsig_shigure::algebra::linear::{AffineSolutionZ, solve_affine_z};
use archsig_shigure::algebra::poly::Poly;
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::algebra::{ExprBindings, FieldCoeff, RingCoeff};
use archsig_shigure::ir::atlas::GraphEdgeSpec;
use archsig_shigure::ir::diagnostics::{
    ChartSupportSpec, NerveEdgeSpec, NerveFaceSpec, SupportedNerveSpec,
};
use archsig_shigure::ir::int_obs::IntObsComplexSpec;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::{Display, Write as _};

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
) -> SupportedNerveSpec {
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
        for (ii, inv) in invs.iter().enumerate() {
            let mut sup: Vec<String> = inv
                .support_fields
                .iter()
                .map(|(t, f)| format!("{t}.{f}"))
                .collect();
            if sup.is_empty() {
                sup.push(format!("{prefix}_inv_{ii}"));
            }
            charts.push(ChartSupportSpec {
                name: inv.name.clone(),
                support: sup,
            });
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
    let mut edges = Vec::new();
    let mut edge_lookup: BTreeMap<(usize, usize), String> = BTreeMap::new();
    for i in 0..charts.len() {
        for j in (i + 1)..charts.len() {
            if !chart_sets[i].is_disjoint(&chart_sets[j]) {
                let ename = format!("e_{i}_{j}");
                edge_lookup.insert((i, j), ename.clone());
                edges.push(NerveEdgeSpec {
                    name: ename,
                    left: charts[i].name.clone(),
                    right: charts[j].name.clone(),
                });
            }
        }
    }

    let mut faces = Vec::new();
    for i in 0..charts.len() {
        for j in (i + 1)..charts.len() {
            for k in (j + 1)..charts.len() {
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

    SupportedNerveSpec {
        charts,
        edges,
        faces,
    }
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
            .and_then(|(_, t)| entity_or_arrow_qname(t))
            .map(ToOwned::to_owned);
        let rp_tq = c
            .params
            .get(1)
            .and_then(|(_, t)| entity_or_arrow_qname(t))
            .map(ToOwned::to_owned);
        let lp_name = c.raw_ast.left_params.first().map(|p| p.name.as_str());
        let rp_name = c.raw_ast.right_params.first().map(|p| p.name.as_str());
        for cl in &c.raw_ast.clauses {
            if let CorrClause::Map { left, right, .. } = cl
                && let (
                    ExprKind::FieldAccess {
                        target: lt,
                        field: lf,
                        ..
                    },
                    ExprKind::FieldAccess {
                        target: rt,
                        field: rf,
                        ..
                    },
                ) = (&left.kind, &right.kind)
                && let (ExprKind::Var(ln), ExprKind::Var(rn)) = (&lt.kind, &rt.kind)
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
                    "fine chart `{}` support {:?} has no covering coarse chart",
                    fc.name, mapped_sup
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
    let lower_group = |invs: &[&IrInvariant],
                       vars_out: &mut Vec<String>|
     -> Result<Vec<(String, PolyExpr)>, String> {
        let mut out = Vec::new();
        for inv in invs {
            if inv.raw_ast.when_expr.is_some() {
                return Err(format!(
                    "compare-reading does not support conditional `when` guard on invariant `{}`",
                    inv.qname
                ));
            }
            if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
                return Err(format!(
                    "compare-reading invariant `{}` must bind 1 entity param and 0 scalar params",
                    inv.qname
                ));
            }
            let (ep, ety) = &inv.entity_params[0];
            let tq = entity_or_arrow_qname(ety)
                .ok_or_else(|| format!("invariant `{}` has non-entity param `{ep}`", inv.qname))?;
            let ent = ir
                .object_model
                .entities
                .get(tq)
                .ok_or_else(|| format!("unknown entity `{tq}` in invariant `{}`", inv.qname))?;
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
                module_name: &inv.module,
                domain: base_domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: BTreeSet::from([ep.clone()]),
                field_vars: fvars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            let polys = formula_to_poly_equations(&inv.raw_ast.body, &penv).map_err(|e| {
                format!("invariant `{}` lowering failed: {}", inv.qname, e.message())
            })?;
            for pe in polys {
                out.push((inv.name.clone(), pe));
            }
        }
        Ok(out)
    };

    let coarse_polys = match lower_group(coarse_invs, &mut var_order_vec) {
        Ok(v) => v,
        Err(msg) => return LawComparisonOutcome::Unsupported(msg),
    };
    let fine_polys = match lower_group(fine_invs, &mut var_order_vec) {
        Ok(v) => v,
        Err(msg) => return LawComparisonOutcome::Unsupported(msg),
    };

    if var_order_vec.is_empty() {
        var_order_vec.push("_c0".to_owned());
    }
    let (_var_order, bindings) = match ExprBindings::from_slices(&var_order_vec, &[], &[]) {
        Ok(b) => b,
        Err(e) => return LawComparisonOutcome::Unsupported(e.to_string()),
    };
    let n = var_order_vec.len();

    let compat_err = match base_domain {
        CoeffDomain::Fp(p) => {
            let Some(zero_fp) = FpElem::zero(p.clone()) else {
                return LawComparisonOutcome::Unsupported(format!(
                    "compare-reading Fp modulus `{p}` is invalid"
                ));
            };
            let lower_fp = |polys: &[(String, PolyExpr)]| -> Result<Vec<Poly<FpElem>>, String> {
                polys
                    .iter()
                    .map(|(_, pe)| Poly::from_expr_fp(pe, &bindings, p).map_err(|e| e.to_string()))
                    .collect()
            };
            let (cp, fp) = match (lower_fp(&coarse_polys), lower_fp(&fine_polys)) {
                (Ok(a), Ok(b)) => (a, b),
                (Err(e), _) | (_, Err(e)) => return LawComparisonOutcome::Unsupported(e),
            };
            if cp.iter().all(Poly::is_affine) && fp.iter().all(Poly::is_affine) {
                let (cm, cr) = polys_to_affine_rows(&cp, n, &zero_fp);
                let (fm, fr) = polys_to_affine_rows(&fp, n, &zero_fp);
                check_affine_field_compat(&cm, &cr, &fm, &fr, n, &zero_fp, &var_order_vec)
            } else {
                compare_canonical_poly_sets(&cp, &fp, canonical_poly_key_field)
            }
        }
        CoeffDomain::Q => {
            let zero_q = Rat::from_int(BigInt::from(0));
            let lower_q = |polys: &[(String, PolyExpr)]| -> Result<Vec<Poly<Rat>>, String> {
                polys
                    .iter()
                    .map(|(_, pe)| Poly::from_expr_q(pe, &bindings).map_err(|e| e.to_string()))
                    .collect()
            };
            let (cp, fp) = match (lower_q(&coarse_polys), lower_q(&fine_polys)) {
                (Ok(a), Ok(b)) => (a, b),
                (Err(e), _) | (_, Err(e)) => return LawComparisonOutcome::Unsupported(e),
            };
            if cp.iter().all(Poly::is_affine) && fp.iter().all(Poly::is_affine) {
                let (cm, cr) = polys_to_affine_rows(&cp, n, &zero_q);
                let (fm, fr) = polys_to_affine_rows(&fp, n, &zero_q);
                check_affine_field_compat(&cm, &cr, &fm, &fr, n, &zero_q, &var_order_vec)
            } else {
                compare_canonical_poly_sets(&cp, &fp, canonical_poly_key_field)
            }
        }
        CoeffDomain::Z => {
            let zero_z = BigInt::zero();
            let lower_z = |polys: &[(String, PolyExpr)]| -> Result<Vec<Poly<BigInt>>, String> {
                polys
                    .iter()
                    .map(|(_, pe)| Poly::from_expr_z(pe, &bindings).map_err(|e| e.to_string()))
                    .collect()
            };
            let (cz, fz) = match (lower_z(&coarse_polys), lower_z(&fine_polys)) {
                (Ok(a), Ok(b)) => (a, b),
                (Err(e), _) | (_, Err(e)) => return LawComparisonOutcome::Unsupported(e),
            };
            if cz.iter().all(Poly::is_affine) && fz.iter().all(Poly::is_affine) {
                let (cm, cr) = polys_to_affine_rows(&cz, n, &zero_z);
                let (fm, fr) = polys_to_affine_rows(&fz, n, &zero_z);
                check_affine_z_compat(&cm, &cr, &fm, &fr, n, &var_order_vec)
            } else {
                compare_canonical_poly_sets(&cz, &fz, canonical_poly_key_z)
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
                SnapViolation::Undet(code, detail, slots) => {
                    return LawComparisonOutcome::Undet {
                        code,
                        detail,
                        slots,
                    };
                }
                SnapViolation::Err(msg) => return LawComparisonOutcome::Unsupported(msg),
            }
        } else {
            0
        };
        let vals = all_sources
            .iter()
            .map(|src| (src.clone(), scalar_for_domain(base_domain, v_int)))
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

fn polys_to_affine_rows<C: RingCoeff>(
    polys: &[Poly<C>],
    n: usize,
    zero: &C,
) -> (Vec<Vec<C>>, Vec<C>) {
    let mut mat = Vec::with_capacity(polys.len());
    let mut rhs = Vec::with_capacity(polys.len());
    for poly in polys {
        let mut row = vec![zero.zero_like(); n];
        let mut const_term = zero.zero_like();
        for (mono, coeff) in poly.terms() {
            if mono.is_one() {
                const_term = coeff.clone();
            } else if let Some(idx) = mono.exps().iter().position(|&e| e > 0) {
                row[idx] = coeff.clone();
            }
        }
        mat.push(row);
        rhs.push(const_term.neg_ref());
    }
    (mat, rhs)
}

fn check_affine_field_compat<C: FieldCoeff + Display>(
    cm: &[Vec<C>],
    cr: &[C],
    fm: &[Vec<C>],
    fr: &[C],
    n: usize,
    zero: &C,
    var_order_vec: &[String],
) -> Option<LawComparisonOutcome> {
    let aug_rref = |m: &[Vec<C>], r: &[C]| -> Result<Vec<Vec<C>>, String> {
        let aug: Vec<Vec<C>> = m
            .iter()
            .zip(r)
            .map(|(row, b)| {
                let mut x = row.clone();
                x.push(b.clone());
                x
            })
            .collect();
        let res = rref_field(&aug, n + 1, zero).map_err(|e| e.to_string())?;
        Ok(res
            .matrix
            .into_iter()
            .filter(|row| row.iter().any(|c| !c.coeff_is_zero()))
            .collect())
    };
    let (crref, frref) = match (aug_rref(cm, cr), aug_rref(fm, fr)) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(e), _) | (_, Err(e)) => return Some(LawComparisonOutcome::Unsupported(e)),
    };
    let c_sol = solve_affine_field(cm, cr, n, zero).map_err(|e| e.to_string());
    let f_sol = solve_affine_field(fm, fr, n, zero).map_err(|e| e.to_string());
    match (c_sol, f_sol) {
        (
            Ok(AffineSolutionField::Consistent {
                particular: cp,
                kernel_basis: ck,
                ..
            }),
            Ok(AffineSolutionField::Consistent {
                particular: fp,
                kernel_basis: fk,
                ..
            }),
        ) => {
            if crref != frref {
                let witness_pt = find_diff_pt_ring(&cp, &ck, &frref, n, zero)
                    .or_else(|| find_diff_pt_ring(&fp, &fk, &crref, n, zero));
                let wit_map = witness_pt
                    .map(|pt| format_witness_pt(var_order_vec, &pt))
                    .unwrap_or_default();
                return Some(LawComparisonOutcome::Incompatible {
                    detail: "coarse and fine required invariant solution spaces differ under correspondence reading".to_owned(),
                    witness: wit_map,
                });
            }
            None
        }
        (
            Ok(AffineSolutionField::Inconsistent { .. }),
            Ok(AffineSolutionField::Consistent { particular, .. }),
        ) => Some(LawComparisonOutcome::Incompatible {
            detail:
                "coarse required invariants are unsatisfiable while fine invariants are satisfiable"
                    .to_owned(),
            witness: format_witness_pt(var_order_vec, &particular),
        }),
        (
            Ok(AffineSolutionField::Consistent { particular, .. }),
            Ok(AffineSolutionField::Inconsistent { .. }),
        ) => Some(LawComparisonOutcome::Incompatible {
            detail:
                "fine required invariants are unsatisfiable while coarse invariants are satisfiable"
                    .to_owned(),
            witness: format_witness_pt(var_order_vec, &particular),
        }),
        (Err(e), _) | (_, Err(e)) => Some(LawComparisonOutcome::Unsupported(e)),
        _ => None,
    }
}

fn format_witness_pt<C: Display>(var_order_vec: &[String], pt: &[C]) -> BTreeMap<String, String> {
    var_order_vec
        .iter()
        .zip(pt)
        .map(|(vn, val)| (vn.clone(), val.to_string()))
        .collect()
}

fn find_diff_pt_ring<C: RingCoeff>(
    part: &[C],
    ker: &[Vec<C>],
    other_aug: &[Vec<C>],
    n: usize,
    zero: &C,
) -> Option<Vec<C>> {
    let satisfies = |pt: &[C]| -> bool {
        other_aug.iter().all(|row| {
            let lhs = row[..n]
                .iter()
                .zip(pt)
                .fold(zero.zero_like(), |acc, (a, x)| acc.add_ref(&a.mul_ref(x)));
            lhs == row[n]
        })
    };
    if !satisfies(part) {
        return Some(part.to_vec());
    }
    for v in ker {
        let cand: Vec<C> = part.iter().zip(v).map(|(a, b)| a.add_ref(b)).collect();
        if !satisfies(&cand) {
            return Some(cand);
        }
    }
    None
}

fn format_canonical_poly_terms<C: RingCoeff + Display>(
    terms: impl Iterator<Item = (Vec<u32>, C)>,
) -> String {
    let mut s = String::new();
    for (exps, coeff) in terms {
        let _ = write!(&mut s, "{exps:?}:{coeff};");
    }
    s
}

fn canonical_poly_key_field<C: FieldCoeff + Display>(poly: &Poly<C>) -> String {
    let Some((_, lead)) = poly.terms().iter().next_back() else {
        return String::new();
    };
    let inv = lead.coeff_inv();
    format_canonical_poly_terms(poly.terms().iter().map(|(m, c)| {
        let norm = if let Some(ref inv_c) = inv {
            c.mul_ref(inv_c)
        } else {
            c.clone()
        };
        (m.exps().to_vec(), norm)
    }))
}

fn canonical_poly_key_z(poly: &Poly<BigInt>) -> String {
    let Some((_, lead)) = poly.terms().iter().next_back() else {
        return String::new();
    };
    let flip = *lead < BigInt::zero();
    format_canonical_poly_terms(poly.terms().iter().map(|(m, c)| {
        let norm = if flip { -c } else { c.clone() };
        (m.exps().to_vec(), norm)
    }))
}

fn compare_canonical_poly_sets<C: RingCoeff>(
    cp: &[Poly<C>],
    fp: &[Poly<C>],
    key_fn: fn(&Poly<C>) -> String,
) -> Option<LawComparisonOutcome> {
    let c_set: BTreeSet<String> = cp.iter().map(key_fn).collect();
    let f_set: BTreeSet<String> = fp.iter().map(key_fn).collect();
    (c_set != f_set).then(|| LawComparisonOutcome::Incompatible {
        detail: "nonlinear coarse and fine polynomial invariants differ".to_owned(),
        witness: BTreeMap::new(),
    })
}

fn augment_rows_z(m: &[Vec<BigInt>], r: &[BigInt]) -> Vec<Vec<BigInt>> {
    m.iter()
        .zip(r)
        .map(|(row, b)| {
            let mut x = row.clone();
            x.push(b.clone());
            x
        })
        .collect()
}

fn check_affine_z_compat(
    cm: &[Vec<BigInt>],
    cr: &[BigInt],
    fm: &[Vec<BigInt>],
    fr: &[BigInt],
    n: usize,
    var_order_vec: &[String],
) -> Option<LawComparisonOutcome> {
    let zero_z = BigInt::zero();
    let c_sol = solve_affine_z(cm, cr, n).map_err(|e| e.to_string());
    let f_sol = solve_affine_z(fm, fr, n).map_err(|e| e.to_string());
    match (c_sol, f_sol) {
        (
            Ok(AffineSolutionZ::Consistent {
                particular: cp,
                kernel_basis: ck,
                ..
            }),
            Ok(AffineSolutionZ::Consistent {
                particular: fp,
                kernel_basis: fk,
                ..
            }),
        ) => {
            let f_aug = augment_rows_z(fm, fr);
            let c_aug = augment_rows_z(cm, cr);
            if let Some(pt) = find_diff_pt_ring(&cp, &ck, &f_aug, n, &zero_z)
                .or_else(|| find_diff_pt_ring(&fp, &fk, &c_aug, n, &zero_z))
            {
                return Some(LawComparisonOutcome::Incompatible {
                    detail: "coarse and fine Z-affine required invariant solution sets differ under correspondence reading".to_owned(),
                    witness: format_witness_pt(var_order_vec, &pt),
                });
            }
            None
        }
        (
            Ok(AffineSolutionZ::Inconsistent { .. }),
            Ok(AffineSolutionZ::Consistent { particular, .. }),
        ) => Some(LawComparisonOutcome::Incompatible {
            detail: "coarse required invariants are unsatisfiable over Z while fine invariants are satisfiable".to_owned(),
            witness: format_witness_pt(var_order_vec, &particular),
        }),
        (
            Ok(AffineSolutionZ::Consistent { particular, .. }),
            Ok(AffineSolutionZ::Inconsistent { .. }),
        ) => Some(LawComparisonOutcome::Incompatible {
            detail: "fine required invariants are unsatisfiable over Z while coarse invariants are satisfiable".to_owned(),
            witness: format_witness_pt(var_order_vec, &particular),
        }),
        (Err(e), _) | (_, Err(e)) => Some(LawComparisonOutcome::Unsupported(e)),
        _ => None,
    }
}

enum SnapViolation {
    Count(i64),
    Interrupted(Signal, String),
    Undet(UndeterminedCode, String, BTreeSet<SlotKey>),
    Err(String),
}

fn eval_inv_violation_on_snap(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    inv: &IrInvariant,
    control: &archsig_common::control::Control,
) -> SnapViolation {
    let (ep, ety) = &inv.entity_params[0];
    let Some(tq) = entity_or_arrow_qname(ety) else {
        return SnapViolation::Err(format!("non-entity param `{ep}` in `{}`", inv.qname));
    };
    let ectx = EvalCtx {
        ir,
        snapshot_id: &snap.id,
        overlay: None,
        post_overlay: None,
        module_name: &inv.module,
        using_schemas: &snap.using_schemas,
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
        match eval_guarded_formula(
            &ectx,
            inv.raw_ast.when_expr.as_ref(),
            &inv.raw_ast.body,
            &env,
            &mut tr,
        ) {
            Ok(EvalVal::Known(IrValue::Bool(true))) => {}
            Ok(EvalVal::Known(IrValue::Bool(false))) => return SnapViolation::Count(1),
            Ok(EvalVal::Unknown { missing_slots }) => {
                return SnapViolation::Undet(
                    UndeterminedCode::UnobservedDependency,
                    format!(
                        "unobserved slot encountered evaluating `{}` on `{}.{sid}`",
                        inv.qname, snap.id
                    ),
                    missing_slots,
                );
            }
            Ok(EvalVal::Known(IrValue::Missing)) => {
                return SnapViolation::Undet(
                    UndeterminedCode::UnobservedDependency,
                    format!(
                        "missing value encountered evaluating `{}` on `{}.{sid}`",
                        inv.qname, snap.id
                    ),
                    BTreeSet::new(),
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
                missing_slots,
                detail,
                ..
            }) => return SnapViolation::Undet(code, detail, missing_slots),
            Err(e) => return SnapViolation::Err(e.to_string()),
        }
    }
    SnapViolation::Count(0)
}

pub(crate) fn scalar_for_domain(domain: &CoeffDomain, n: i64) -> ScalarLit {
    match domain {
        CoeffDomain::Z => ScalarLit::int(n),
        CoeffDomain::Q => ScalarLit::rat(n, 1).unwrap_or_else(|| ScalarLit::int(n)),
        CoeffDomain::Fp(m) => {
            ScalarLit::fp(BigInt::from(n), m.clone()).unwrap_or_else(|| ScalarLit::int(0))
        }
    }
}

pub(crate) fn const_expr(domain: &CoeffDomain, n: i64) -> PolyExpr {
    PolyExpr::Const(scalar_for_domain(domain, n))
}

pub(crate) fn lit_to_i64(s: &ScalarLit) -> i64 {
    match s {
        ScalarLit::Z(n) => i64::try_from(n).unwrap_or(0),
        ScalarLit::Q { num, .. } => i64::try_from(num).unwrap_or(0),
        ScalarLit::Fp { value, .. } => i64::try_from(value).unwrap_or(0),
    }
}
