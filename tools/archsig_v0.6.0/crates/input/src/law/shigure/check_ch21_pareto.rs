//! `shigure repair_obs` の `overwrite_pareto` 静的意味検査（#6835）。

use super::ast_ch21::*;
use super::ast_ext::ShigureScalarLit;
use super::check::{CResult, CoordCheckCtx, check_member_coord_value};
use super::check_ch21::{check_int_lit, check_int_matrix, check_lit_matrix};
use super::check_ext_common::check_scalar_lit;
use super::check_phase4_lift_artin::p4_type_err;
use super::check_phase5_common::check_nonnegative_cost_lit;
use super::*;
use crate::law::ast::Span;
use crate::law::check::{Checker, duplicate, reference};
use archsig_common::control::Control;
use archsig_common::json::InputError;
use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use std::collections::HashSet;

fn check_positive_rat_lit<E: InputError>(
    lit: &ShigureScalarLit,
    span: Span,
    context: &str,
) -> CResult<(), E> {
    match lit {
        ShigureScalarLit::Int(n) => {
            if !n.is_positive() {
                return p4_type_err(span, format!("{context} weight must be positive"));
            }
            Ok(())
        }
        ShigureScalarLit::Rat { num, den } => {
            if *den <= BigInt::zero() || !num.is_positive() {
                return p4_type_err(span, format!("{context} weight must be positive rational"));
            }
            Ok(())
        }
        ShigureScalarLit::Fp { .. } => p4_type_err(
            span,
            format!("{context} weight cannot be finite-field literal"),
        ),
    }
}

pub(super) fn check_overwrite_pareto<E: InputError>(
    raw: &RawOverwriteParetoSpec,
    coeff_domain: &ShigureCoeffDomain,
    r_idx: usize,
    checker: &Checker<'_, E>,
    control: &Control,
    context: &str,
) -> CResult<ShigureOverwriteParetoSpec, E> {
    if raw.nucleus_dim == 0 {
        return p4_type_err(raw.span, format!("{context} nucleus_dim must be >= 1"));
    }
    let d = raw.nucleus_dim;
    let n = raw.input_dim;
    let coord_ctx = CoordCheckCtx {
        coeff_domain,
        r_idx,
        checker,
        control,
    };

    let mut edge_names = HashSet::new();
    let mut checked_edges = Vec::with_capacity(raw.edges.len());
    for e in &raw.edges {
        if !edge_names.insert(e.id.name.as_str()) {
            return duplicate(
                e.id.span,
                format!(
                    "duplicate edge `{}` in {context} overwrite_pareto",
                    e.id.name
                ),
            );
        }
        let linear = check_lit_matrix(
            &e.linear,
            d,
            d,
            coeff_domain,
            e.span,
            control,
            &format!("{context} edge `{}` linear", e.id.name),
        )?;
        if e.base_translation.len() != d {
            return p4_type_err(
                e.span,
                format!(
                    "{context} edge `{}` base_translation length {} != nucleus_dim {d}",
                    e.id.name,
                    e.base_translation.len()
                ),
            );
        }
        let base_translation = e
            .base_translation
            .iter()
            .map(|v| check_member_coord_value(v, &coord_ctx, e.span))
            .collect::<CResult<Vec<_>, E>>()?;
        let input_matrix = check_lit_matrix(
            &e.input_matrix,
            d,
            n,
            coeff_domain,
            e.span,
            control,
            &format!("{context} edge `{}` input_matrix", e.id.name),
        )?;
        checked_edges.push(ShigureOverwriteEdge {
            id: e.id.name.clone(),
            linear,
            base_translation,
            input_matrix,
            span: e.span,
        });
    }

    let mut face_names = HashSet::new();
    let mut checked_faces = Vec::with_capacity(raw.faces.len());
    for f in &raw.faces {
        if !face_names.insert(f.id.name.as_str()) {
            return duplicate(
                f.id.span,
                format!(
                    "duplicate face `{}` in {context} overwrite_pareto",
                    f.id.name
                ),
            );
        }
        let mut left = Vec::with_capacity(f.left.len());
        for eid in &f.left {
            if !edge_names.contains(eid.name.as_str()) {
                return reference(
                    eid.span,
                    format!("unknown edge `{}` in face `{}` left", eid.name, f.id.name),
                );
            }
            left.push(eid.name.clone());
        }
        let mut right = Vec::with_capacity(f.right.len());
        for eid in &f.right {
            if !edge_names.contains(eid.name.as_str()) {
                return reference(
                    eid.span,
                    format!("unknown edge `{}` in face `{}` right", eid.name, f.id.name),
                );
            }
            right.push(eid.name.clone());
        }
        if f.base_comparison.len() != d {
            return p4_type_err(
                f.span,
                format!(
                    "{context} face `{}` base_comparison length {} != nucleus_dim {d}",
                    f.id.name,
                    f.base_comparison.len()
                ),
            );
        }
        let base_comparison = f
            .base_comparison
            .iter()
            .map(|v| check_member_coord_value(v, &coord_ctx, f.span))
            .collect::<CResult<Vec<_>, E>>()?;
        let input_matrix = check_lit_matrix(
            &f.input_matrix,
            d,
            n,
            coeff_domain,
            f.span,
            control,
            &format!("{context} face `{}` input_matrix", f.id.name),
        )?;
        checked_faces.push(ShigureOverwriteFace {
            id: f.id.name.clone(),
            left,
            right,
            base_comparison,
            input_matrix,
            span: f.span,
        });
    }

    let v0 = raw
        .v0
        .as_ref()
        .map(|vals| {
            if vals.len() != n {
                return p4_type_err(
                    raw.span,
                    format!("{context} v0 length {} != input_dim {n}", vals.len()),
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
                n,
                k_cols,
                raw.span,
                &format!("{context} lattice_generators"),
            )
        })
        .transpose()?;

    let mut point_names = HashSet::new();
    let mut checked_points = Vec::with_capacity(raw.input_points.len());
    for pt in &raw.input_points {
        if !point_names.insert(pt.id.name.as_str()) {
            return duplicate(
                pt.id.span,
                format!("duplicate input_point `{}` in {context}", pt.id.name),
            );
        }
        if pt.values.len() != n {
            return p4_type_err(
                pt.span,
                format!(
                    "{context} input_point `{}` length {} != input_dim {n}",
                    pt.id.name,
                    pt.values.len()
                ),
            );
        }
        let values = pt
            .values
            .iter()
            .map(|v| check_member_coord_value(v, &coord_ctx, pt.span))
            .collect::<CResult<Vec<_>, E>>()?;
        checked_points.push(ShigureOverwriteInputPoint {
            id: pt.id.name.clone(),
            values,
            span: pt.span,
        });
    }

    let mut query_names = HashSet::new();
    let mut checked_queries = Vec::with_capacity(raw.queries.len());
    for q in &raw.queries {
        if !query_names.insert(q.id.name.as_str()) {
            return duplicate(
                q.id.span,
                format!("duplicate query `{}` in {context}", q.id.name),
            );
        }
        check_nonnegative_cost_lit(&q.cost, q.span, &format!("{context} query `{}`", q.id.name))?;
        let kind = match &q.kind {
            RawOverwriteQueryKind::Linear { coeffs } => {
                if coeffs.len() != n {
                    return p4_type_err(
                        q.span,
                        format!(
                            "{context} query `{}` coeff length {} != input_dim {n}",
                            q.id.name,
                            coeffs.len()
                        ),
                    );
                }
                for lit in coeffs {
                    check_scalar_lit(lit, coeff_domain, q.span, control)?;
                }
                ShigureOverwriteQueryKind::Linear {
                    coeffs: coeffs.clone(),
                }
            }
            RawOverwriteQueryKind::Residue { coeffs, modulus } => {
                if !matches!(coeff_domain, ShigureCoeffDomain::Z) {
                    return p4_type_err(
                        q.span,
                        format!("{context} residue query `{}` requires domain Z", q.id.name),
                    );
                }
                if !modulus.is_positive() {
                    return p4_type_err(
                        q.span,
                        format!(
                            "{context} residue query `{}` modulus must be positive",
                            q.id.name
                        ),
                    );
                }
                if coeffs.len() != n {
                    return p4_type_err(
                        q.span,
                        format!(
                            "{context} query `{}` coeff length {} != input_dim {n}",
                            q.id.name,
                            coeffs.len()
                        ),
                    );
                }
                let cs = coeffs
                    .iter()
                    .map(|l| check_int_lit(l, q.span, &q.id.name))
                    .collect::<CResult<Vec<_>, E>>()?;
                ShigureOverwriteQueryKind::Residue {
                    coeffs: cs,
                    modulus: modulus.clone(),
                }
            }
        };
        let origin = super::check_family::check_origin_ref(&q.origin, context)?;
        checked_queries.push(ShigureOverwriteQuery {
            id: q.id.name.clone(),
            kind,
            cost: q.cost.clone(),
            origin,
            span: q.span,
        });
    }

    let mut scope_names = HashSet::new();
    let mut checked_scopes = Vec::with_capacity(raw.scopes.len());
    for s in &raw.scopes {
        if !scope_names.insert(s.id.name.as_str()) {
            return duplicate(
                s.id.span,
                format!("duplicate scope `{}` in {context}", s.id.name),
            );
        }
        check_nonnegative_cost_lit(&s.cost, s.span, &format!("{context} scope `{}`", s.id.name))?;
        let mut seen_e = HashSet::new();
        let mut s_edges = Vec::with_capacity(s.edges.len());
        for eid in &s.edges {
            if !edge_names.contains(eid.name.as_str()) {
                return reference(
                    eid.span,
                    format!("unknown edge `{}` in scope `{}`", eid.name, s.id.name),
                );
            }
            if !seen_e.insert(eid.name.as_str()) {
                return duplicate(
                    eid.span,
                    format!("duplicate edge `{}` in scope `{}`", eid.name, s.id.name),
                );
            }
            s_edges.push(eid.name.clone());
        }
        checked_scopes.push(ShigureOverwriteScope {
            id: s.id.name.clone(),
            edges: s_edges,
            cost: s.cost.clone(),
            span: s.span,
        });
    }

    let mut checked_comparisons = Vec::with_capacity(raw.comparisons.len());
    for (a, b, c_span) in &raw.comparisons {
        if !scope_names.contains(a.name.as_str()) {
            return reference(
                *c_span,
                format!("unknown scope `{}` in `compare_overwrites`", a.name),
            );
        }
        if !scope_names.contains(b.name.as_str()) {
            return reference(
                *c_span,
                format!("unknown scope `{}` in `compare_overwrites`", b.name),
            );
        }
        checked_comparisons.push((a.name.clone(), b.name.clone()));
    }

    let mut w_names = HashSet::new();
    let mut checked_weights = Vec::with_capacity(raw.weight_queries.len());
    for w in &raw.weight_queries {
        if !w_names.insert(w.id.name.as_str()) {
            return duplicate(
                w.id.span,
                format!("duplicate weight_query `{}` in {context}", w.id.name),
            );
        }
        check_positive_rat_lit(
            &w.alpha,
            w.span,
            &format!("{context} weight_query `{}` alpha", w.id.name),
        )?;
        check_positive_rat_lit(
            &w.beta,
            w.span,
            &format!("{context} weight_query `{}` beta", w.id.name),
        )?;
        checked_weights.push(ShigureParetoWeightQuery {
            id: w.id.name.clone(),
            alpha: w.alpha.clone(),
            beta: w.beta.clone(),
            span: w.span,
        });
    }

    Ok(ShigureOverwriteParetoSpec {
        mode: raw.mode,
        nucleus_dim: raw.nucleus_dim,
        input_dim: raw.input_dim,
        edges: checked_edges,
        faces: checked_faces,
        v0,
        lattice_generators,
        empty_family: raw.empty_family,
        input_points: checked_points,
        queries: checked_queries,
        scopes: checked_scopes,
        comparisons: checked_comparisons,
        weight_queries: checked_weights,
        span: raw.span,
    })
}
