//! `shigure repair_obs` 宣言（AAT 第21章後半 §21.8–21.14）の静的意味検査。

use super::ast_ch21::*;
use super::ast_ext::ShigureScalarLit;
use super::check::{
    CResult, CoordCheckCtx, DeclCategory, check_coeff_domain, check_member_coord_value,
    resolve_shigure_ref,
};
use super::check_ch21_pareto::check_overwrite_pareto;
use super::check_ext_common::check_scalar_lit;
use super::check_phase4_lift_artin::{check_p4_origins, p4_type_err};
use super::check_phase5_common::{check_nonnegative_cost_lit, check_symbolic_value};
use super::*;
use crate::law::ast::Span;
use crate::law::check::{Checker, duplicate, full, reference};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::InputError;
use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use std::collections::{HashMap, HashSet};

pub(super) fn check_all_ch21_tasks<E: InputError>(
    checker: &Checker<'_, E>,
    index: &HashMap<String, (DeclCategory, Span, usize)>,
    out: &mut CheckedShigureDecls,
    edges: &mut Vec<(usize, usize, Span)>,
    control: &Control,
) -> CResult<(), E> {
    let readings = checker.ast.clone();
    for (r_idx, r) in readings.iter().enumerate() {
        for d in &r.shigure_decls {
            if let ShigureDeclAst::RepairObs(raw) = d {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                let checked = check_repair_obs(
                    raw.as_ref(),
                    r_idx,
                    &r.name.name,
                    checker,
                    index,
                    edges,
                    control,
                )?;
                out.repair_obs_tasks.insert(checked.name.clone(), checked);
            }
        }
    }
    Ok(())
}

fn check_repair_obs<E: InputError>(
    raw: &RawRepairObsTask,
    r_idx: usize,
    reading_name: &str,
    checker: &Checker<'_, E>,
    index: &HashMap<String, (DeclCategory, Span, usize)>,
    edges: &mut Vec<(usize, usize, Span)>,
    control: &Control,
) -> CResult<ShigureRepairObsTask, E> {
    let full_name = full(reading_name, &[&raw.name.name]);
    let context = format!("`shigure repair_obs` `{}`", raw.name.name);
    let coeff_domain = check_coeff_domain(&raw.domain, control)?;
    let origins = check_p4_origins(&raw.origins, raw.span, &context)?;

    let adaptive = raw
        .adaptive
        .as_ref()
        .map(|a| {
            check_adaptive(
                a,
                r_idx,
                reading_name,
                checker,
                index,
                edges,
                control,
                &context,
            )
        })
        .transpose()?;
    let conservation = raw
        .conservation
        .as_ref()
        .map(|c| check_conservation(c, &coeff_domain, control, &context))
        .transpose()?;
    let integer_sufficiency = raw
        .integer_sufficiency
        .as_ref()
        .map(|i| check_integer_sufficiency(i, &coeff_domain, r_idx, checker, control, &context))
        .transpose()?;
    let overwrite_pareto = raw
        .overwrite_pareto
        .as_ref()
        .map(|o| check_overwrite_pareto(o, &coeff_domain, r_idx, checker, control, &context))
        .transpose()?;

    Ok(ShigureRepairObsTask {
        name: full_name,
        reading: reading_name.to_owned(),
        coeff_domain,
        origins,
        adaptive,
        conservation,
        integer_sufficiency,
        overwrite_pareto,
        span: raw.span,
    })
}

pub(super) fn check_int_lit<E: InputError>(
    lit: &ShigureScalarLit,
    span: Span,
    context: &str,
) -> CResult<BigInt, E> {
    match lit {
        ShigureScalarLit::Int(n) => Ok(n.clone()),
        _ => p4_type_err(span, format!("expected integer literal in {context}")),
    }
}

pub(super) fn check_lit_matrix<E: InputError>(
    rows: &[Vec<ShigureScalarLit>],
    expected_rows: usize,
    expected_cols: usize,
    coeff_domain: &ShigureCoeffDomain,
    span: Span,
    control: &Control,
    label: &str,
) -> CResult<Vec<Vec<ShigureScalarLit>>, E> {
    if (expected_rows == 0 || expected_cols == 0) && rows.is_empty() {
        return Ok(vec![
            vec![
                ShigureScalarLit::Int(BigInt::zero());
                expected_cols
            ];
            expected_rows
        ]);
    }
    if rows.len() != expected_rows {
        return p4_type_err(
            span,
            format!(
                "{label} row count {} != expected {expected_rows}",
                rows.len()
            ),
        );
    }
    let mut out = Vec::with_capacity(expected_rows);
    for row in rows {
        if row.len() != expected_cols {
            return p4_type_err(
                span,
                format!(
                    "{label} row width {} != expected {expected_cols}",
                    row.len()
                ),
            );
        }
        for lit in row {
            check_scalar_lit(lit, coeff_domain, span, control)?;
        }
        out.push(row.clone());
    }
    Ok(out)
}

pub(super) fn check_int_matrix<E: InputError>(
    rows: &[Vec<ShigureScalarLit>],
    expected_rows: usize,
    expected_cols: usize,
    span: Span,
    label: &str,
) -> CResult<Vec<Vec<BigInt>>, E> {
    if (expected_rows == 0 || expected_cols == 0) && rows.is_empty() {
        return Ok(vec![vec![BigInt::zero(); expected_cols]; expected_rows]);
    }
    if rows.len() != expected_rows {
        return p4_type_err(
            span,
            format!(
                "{label} row count {} != expected {expected_rows}",
                rows.len()
            ),
        );
    }
    let mut out = Vec::with_capacity(expected_rows);
    for row in rows {
        if row.len() != expected_cols {
            return p4_type_err(
                span,
                format!(
                    "{label} row width {} != expected {expected_cols}",
                    row.len()
                ),
            );
        }
        let mut int_row = Vec::with_capacity(expected_cols);
        for lit in row {
            int_row.push(check_int_lit(lit, span, label)?);
        }
        out.push(int_row);
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn check_adaptive<E: InputError>(
    raw: &RawAdaptiveSpec,
    r_idx: usize,
    reading_name: &str,
    checker: &Checker<'_, E>,
    index: &HashMap<String, (DeclCategory, Span, usize)>,
    edges: &mut Vec<(usize, usize, Span)>,
    control: &Control,
    context: &str,
) -> CResult<ShigureAdaptiveSpec, E> {
    match raw {
        RawAdaptiveSpec::FromObservations {
            observations_task,
            span,
        } => {
            let obs_fq = resolve_shigure_ref(
                observations_task,
                DeclCategory::Observations,
                r_idx,
                reading_name,
                checker,
                index,
                edges,
            )?;
            Ok(ShigureAdaptiveSpec::FromObservations {
                observations_task: obs_fq,
                span: *span,
            })
        }
        RawAdaptiveSpec::Direct {
            queries,
            candidates,
            span,
        } => {
            let mut seen_q = HashSet::new();
            let mut with_cost = 0usize;
            let mut without_cost = 0usize;
            let mut checked_queries = Vec::with_capacity(queries.len());
            for q in queries {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                if !seen_q.insert(q.id.name.clone()) {
                    return duplicate(
                        q.id.span,
                        format!("duplicate query `{}` in {context} adaptive", q.id.name),
                    );
                }
                if let Some(c) = &q.cost {
                    check_nonnegative_cost_lit(
                        c,
                        q.span,
                        &format!("{context} query `{}`", q.id.name),
                    )?;
                    with_cost += 1;
                } else {
                    without_cost += 1;
                }
                let origin = super::check_family::check_origin_ref(&q.origin, context)?;
                checked_queries.push(ShigureAdaptiveQuery {
                    id: q.id.name.clone(),
                    cost: q.cost.clone(),
                    origin,
                    span: q.span,
                });
            }
            if with_cost > 0 && without_cost > 0 {
                return p4_type_err(
                    *span,
                    format!(
                        "{context} adaptive must either specify `cost` on every query or on none"
                    ),
                );
            }
            let mut seen_c = HashSet::new();
            let mut checked_cands = Vec::with_capacity(candidates.len());
            for c in candidates {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                if !seen_c.insert(c.id.name.as_str()) {
                    return duplicate(
                        c.id.span,
                        format!("duplicate candidate `{}` in {context} adaptive", c.id.name),
                    );
                }
                let mut seen_resp = HashSet::new();
                let mut resp_map = HashMap::with_capacity(c.responses.len());
                for (qid, val, r_span) in &c.responses {
                    if !seen_q.contains(&qid.name) {
                        return reference(
                            qid.span,
                            format!("unknown query `{}` in candidate `{}`", qid.name, c.id.name),
                        );
                    }
                    if !seen_resp.insert(qid.name.as_str()) {
                        return duplicate(
                            *r_span,
                            format!(
                                "duplicate response for query `{}` in candidate `{}`",
                                qid.name, c.id.name
                            ),
                        );
                    }
                    let checked_val = check_symbolic_value(val, r_idx, checker, context)?;
                    resp_map.insert(qid.name.clone(), checked_val);
                }
                let mut ordered_resps = Vec::with_capacity(checked_queries.len());
                for q in &checked_queries {
                    let Some(val) = resp_map.remove(&q.id) else {
                        return p4_type_err(
                            c.span,
                            format!(
                                "candidate `{}` in {context} adaptive is missing response for query `{}`",
                                c.id.name, q.id
                            ),
                        );
                    };
                    ordered_resps.push((q.id.clone(), val));
                }
                checked_cands.push(ShigureAdaptiveCandidate {
                    id: c.id.name.clone(),
                    output: c.output.clone(),
                    responses: ordered_resps,
                    span: c.span,
                });
            }
            Ok(ShigureAdaptiveSpec::Direct {
                queries: checked_queries,
                candidates: checked_cands,
                span: *span,
            })
        }
    }
}

fn check_conservation<E: InputError>(
    raw: &RawConservationSpec,
    coeff_domain: &ShigureCoeffDomain,
    control: &Control,
    context: &str,
) -> CResult<ShigureConservationSpec, E> {
    let finite_exponent = match &raw.finite_exponent {
        Some((m, m_span)) => {
            if *m < BigInt::from(2) {
                return p4_type_err(*m_span, format!("{context} finite_exponent must be >= 2"));
            }
            if !matches!(coeff_domain, ShigureCoeffDomain::Z) {
                return p4_type_err(
                    *m_span,
                    format!("{context} finite_exponent requires `domain Z`"),
                );
            }
            Some(m.clone())
        }
        None => None,
    };

    let d0 = check_lit_matrix(
        &raw.d0,
        raw.dim1,
        raw.dim0,
        coeff_domain,
        raw.span,
        control,
        &format!("{context} conservation d0"),
    )?;
    let d1 = check_lit_matrix(
        &raw.d1,
        raw.dim2,
        raw.dim1,
        coeff_domain,
        raw.span,
        control,
        &format!("{context} conservation d1"),
    )?;

    let mut covered = vec![false; raw.dim1];
    for &idx in &raw.always_allowed {
        if idx >= raw.dim1 {
            return p4_type_err(
                raw.span,
                format!(
                    "{context} always_allowed coord {idx} out of range 0..{}",
                    raw.dim1
                ),
            );
        }
        if covered[idx] {
            return duplicate(
                raw.span,
                format!("{context} duplicate coordinate {idx} in always_allowed"),
            );
        }
        covered[idx] = true;
    }

    let mut edge_names = HashSet::new();
    let mut checked_edges = Vec::with_capacity(raw.edges.len());
    for e in &raw.edges {
        if !edge_names.insert(e.id.name.as_str()) {
            return duplicate(
                e.id.span,
                format!("duplicate edge `{}` in {context} conservation", e.id.name),
            );
        }
        for &idx in &e.coords {
            if idx >= raw.dim1 {
                return p4_type_err(
                    e.span,
                    format!(
                        "{context} edge `{}` coord {idx} out of range 0..{}",
                        e.id.name, raw.dim1
                    ),
                );
            }
            if covered[idx] {
                return duplicate(
                    e.span,
                    format!(
                        "{context} coordinate {idx} assigned multiple times across always_allowed/edges"
                    ),
                );
            }
            covered[idx] = true;
        }
        checked_edges.push(ShigureConservationEdge {
            id: e.id.name.clone(),
            coords: e.coords.clone(),
            span: e.span,
        });
    }
    if let Some(missing_idx) = covered.iter().position(|&c| !c) {
        return p4_type_err(
            raw.span,
            format!(
                "{context} conservation coordinate {missing_idx} is neither in `always_allowed` nor in any `edge`"
            ),
        );
    }

    let mut scope_names = HashSet::new();
    let mut checked_scopes = Vec::with_capacity(raw.scopes.len());
    for s in &raw.scopes {
        if !scope_names.insert(s.id.name.as_str()) {
            return duplicate(
                s.id.span,
                format!("duplicate scope `{}` in {context} conservation", s.id.name),
            );
        }
        let mut seen_e = HashSet::new();
        let mut edge_ids = Vec::with_capacity(s.edges.len());
        for eid in &s.edges {
            if !edge_names.contains(eid.name.as_str()) {
                return reference(
                    eid.span,
                    format!(
                        "unknown edge `{}` in scope `{}` ({context})",
                        eid.name, s.id.name
                    ),
                );
            }
            if !seen_e.insert(eid.name.as_str()) {
                return duplicate(
                    eid.span,
                    format!("duplicate edge `{}` in scope `{}`", eid.name, s.id.name),
                );
            }
            edge_ids.push(eid.name.clone());
        }
        checked_scopes.push(ShigureConservationScope {
            id: s.id.name.clone(),
            edges: edge_ids,
            span: s.span,
        });
    }

    Ok(ShigureConservationSpec {
        finite_exponent,
        dim0: raw.dim0,
        dim1: raw.dim1,
        dim2: raw.dim2,
        d0,
        d1,
        always_allowed: raw.always_allowed.clone(),
        edges: checked_edges,
        scopes: checked_scopes,
        span: raw.span,
    })
}

fn check_integer_sufficiency<E: InputError>(
    raw: &RawIntegerSufficiencySpec,
    coeff_domain: &ShigureCoeffDomain,
    r_idx: usize,
    checker: &Checker<'_, E>,
    control: &Control,
    context: &str,
) -> CResult<ShigureIntegerSufficiencySpec, E> {
    if !matches!(coeff_domain, ShigureCoeffDomain::Z) {
        return p4_type_err(
            raw.span,
            format!("{context} integer_sufficiency requires `domain Z`"),
        );
    }
    let q_rows = raw.d_matrix.len();
    let d_matrix = check_int_matrix(
        &raw.d_matrix,
        q_rows,
        raw.num_repair_vars,
        raw.span,
        &format!("{context} d_matrix"),
    )?;
    let b_matrix = check_int_matrix(
        &raw.b_matrix,
        q_rows,
        raw.num_input_vars,
        raw.span,
        &format!("{context} b_matrix"),
    )?;
    let coord_ctx = CoordCheckCtx {
        coeff_domain,
        r_idx,
        checker,
        control,
    };
    if raw.b0.len() != q_rows {
        return p4_type_err(
            raw.span,
            format!(
                "{context} b0 length {} != d_matrix row count {q_rows}",
                raw.b0.len()
            ),
        );
    }
    let b0 = raw
        .b0
        .iter()
        .map(|v| check_member_coord_value(v, &coord_ctx, raw.span))
        .collect::<CResult<Vec<_>, E>>()?;
    let v0 = raw
        .v0
        .as_ref()
        .map(|vals| {
            if vals.len() != raw.num_input_vars {
                return p4_type_err(
                    raw.span,
                    format!(
                        "{context} v0 length {} != num_input_vars {}",
                        vals.len(),
                        raw.num_input_vars
                    ),
                );
            }
            vals.iter()
                .map(|v| check_member_coord_value(v, &coord_ctx, raw.span))
                .collect::<CResult<Vec<_>, E>>()
        })
        .transpose()?;

    let lattice_generators = raw
        .lattice_generators
        .as_ref()
        .map(|rows| {
            let k_cols = rows.first().map_or(0, Vec::len);
            check_int_matrix(
                rows,
                raw.num_input_vars,
                k_cols,
                raw.span,
                &format!("{context} lattice_generators"),
            )
        })
        .transpose()?;

    let mut seen_q = HashSet::new();
    let mut with_cost = 0usize;
    let mut without_cost = 0usize;
    let mut checked_queries = Vec::with_capacity(raw.queries.len());
    for q in &raw.queries {
        if !seen_q.insert(q.id.name.as_str()) {
            return duplicate(
                q.id.span,
                format!(
                    "duplicate query `{}` in {context} integer_sufficiency",
                    q.id.name
                ),
            );
        }
        let kind = match &q.kind {
            RawIntegerQueryKind::Linear { coeffs } => {
                if coeffs.len() != raw.num_input_vars {
                    return p4_type_err(
                        q.span,
                        format!(
                            "{context} query `{}` coeff length {} != num_input_vars {}",
                            q.id.name,
                            coeffs.len(),
                            raw.num_input_vars
                        ),
                    );
                }
                let cs = coeffs
                    .iter()
                    .map(|l| check_int_lit(l, q.span, &q.id.name))
                    .collect::<CResult<Vec<_>, E>>()?;
                ShigureIntegerQueryKind::Linear { coeffs: cs }
            }
            RawIntegerQueryKind::Residue { coeffs, modulus } => {
                if !modulus.is_positive() {
                    return p4_type_err(
                        q.span,
                        format!(
                            "{context} residue query `{}` modulus must be positive",
                            q.id.name
                        ),
                    );
                }
                if coeffs.len() != raw.num_input_vars {
                    return p4_type_err(
                        q.span,
                        format!(
                            "{context} query `{}` coeff length {} != num_input_vars {}",
                            q.id.name,
                            coeffs.len(),
                            raw.num_input_vars
                        ),
                    );
                }
                let cs = coeffs
                    .iter()
                    .map(|l| check_int_lit(l, q.span, &q.id.name))
                    .collect::<CResult<Vec<_>, E>>()?;
                ShigureIntegerQueryKind::Residue {
                    coeffs: cs,
                    modulus: modulus.clone(),
                }
            }
        };
        if let Some(c) = &q.cost {
            check_nonnegative_cost_lit(c, q.span, &format!("{context} query `{}`", q.id.name))?;
            with_cost += 1;
        } else {
            without_cost += 1;
        }
        let origin = super::check_family::check_origin_ref(&q.origin, context)?;
        checked_queries.push(ShigureIntegerQuery {
            id: q.id.name.clone(),
            kind,
            cost: q.cost.clone(),
            origin,
            span: q.span,
        });
    }
    if with_cost > 0 && without_cost > 0 {
        return p4_type_err(
            raw.span,
            format!(
                "{context} integer_sufficiency must either specify `cost` on every query or on none"
            ),
        );
    }

    Ok(ShigureIntegerSufficiencySpec {
        num_repair_vars: raw.num_repair_vars,
        num_input_vars: raw.num_input_vars,
        d_matrix,
        b_matrix,
        b0,
        v0,
        lattice_generators,
        empty_family: raw.empty_family,
        queries: checked_queries,
        span: raw.span,
    })
}
