//! `shigure multi_lift` 宣言（AAT 第12章 §12.8–12.10）の静的意味検査。

use super::ast_ch12::*;
use super::ast_phase3::RawMemberCoordValue;
use super::check::{
    CResult, CoordCheckCtx, LiteralDomainRule, check_coeff_domain, check_member_coord_value,
    check_poly_literals, check_poly_vars,
};
use super::check_phase4_lift_artin::{check_p4_origins, p4_type_err};
use super::*;
use crate::law::ast::{Ident, Span};
use crate::law::check::{Checker, duplicate, reference};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::InputError;
use std::collections::{BTreeMap, HashMap, HashSet};

pub(super) fn check_all_ch12_tasks<E: InputError>(
    checker: &Checker<'_, E>,
    out: &mut CheckedShigureDecls,
    control: &Control,
) -> CResult<(), E> {
    let readings = checker.ast.clone();
    for (r_idx, r) in readings.iter().enumerate() {
        for d in &r.shigure_decls {
            if let ShigureDeclAst::MultiLift(raw) = d {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                let checked =
                    check_multi_lift(raw.as_ref(), r_idx, &r.name.name, checker, control)?;
                out.multi_lift_tasks.insert(checked.name.clone(), checked);
            }
        }
    }
    Ok(())
}

fn check_multi_lift<E: InputError>(
    raw: &RawMultiLiftTask,
    r_idx: usize,
    reading_name: &str,
    checker: &Checker<'_, E>,
    control: &Control,
) -> CResult<ShigureMultiLiftTask, E> {
    let full_name = crate::law::check::full(reading_name, &[&raw.name.name]);
    let context = format!("`shigure multi_lift` `{}`", raw.name.name);
    let coeff_domain = match &raw.domain {
        Some(dom) => check_coeff_domain(dom, control)?,
        None => ShigureCoeffDomain::Q,
    };
    let origins = check_p4_origins(&raw.origins, raw.span, &context)?;

    let coord_ctx = CoordCheckCtx {
        coeff_domain: &coeff_domain,
        r_idx,
        checker,
        control,
    };
    let mut seen_coords = HashSet::new();
    let mut coord_names: HashSet<String> = HashSet::new();
    let mut observed_coords = Vec::with_capacity(raw.observed_coords.len());
    for c in &raw.observed_coords {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !seen_coords.insert(c.id.name.as_str()) {
            return duplicate(
                c.id.span,
                format!("duplicate coord `{}` in {context}", c.id.name),
            );
        }
        coord_names.insert(c.id.name.clone());
        let val = check_member_coord_value(&c.value, &coord_ctx, c.span)?;
        observed_coords.push(ShigureMultiLiftCoordSpec {
            id: c.id.name.clone(),
            value: val,
            span: c.span,
        });
    }

    let triple_lift = match &raw.triple_lift {
        Some(raw_tl) => Some(check_triple_lift(
            raw_tl,
            &coord_names,
            &coord_ctx,
            &coeff_domain,
            control,
        )?),
        None => None,
    };
    let nonabelian_overlap = match &raw.nonabelian_overlap {
        Some(raw_ov) => Some(check_overlap(raw_ov, control)?),
        None => None,
    };
    let future_req = match &raw.future_req {
        Some(raw_fr) => Some(check_future_req(
            raw_fr,
            &coord_names,
            &coord_ctx,
            &coeff_domain,
            control,
        )?),
        None => None,
    };

    if triple_lift.is_none() && nonabelian_overlap.is_none() && future_req.is_none() {
        return p4_type_err(
            raw.span,
            format!("{context} requires `triple_lift`, `nonabelian_overlap`, or `future_req`"),
        );
    }

    Ok(ShigureMultiLiftTask {
        name: full_name,
        reading: reading_name.to_owned(),
        coeff_domain,
        origins,
        observed_coords,
        triple_lift,
        nonabelian_overlap,
        future_req,
        span: raw.span,
    })
}

fn check_unique_ident_list<E: InputError>(
    raw: Option<&(Vec<Ident>, Span)>,
    allow_empty: bool,
    label: &str,
    parent_span: Span,
) -> CResult<(Vec<String>, Span), E> {
    let Some((items, span)) = raw else {
        return p4_type_err(parent_span, format!("{label} clause is required"));
    };
    if !allow_empty && items.is_empty() {
        return p4_type_err(*span, format!("{label} cannot be empty"));
    }
    let mut seen = HashSet::new();
    let mut names = Vec::with_capacity(items.len());
    for id in items {
        if !seen.insert(id.name.as_str()) {
            return duplicate(id.span, format!("duplicate `{}` in {label}", id.name));
        }
        names.push(id.name.clone());
    }
    Ok((names, *span))
}

fn check_laws_vec<E: InputError>(
    raw_laws: &[RawMultiLiftLawDecl],
    coeff_domain: &ShigureCoeffDomain,
    allowed: &HashSet<&str>,
    context: &str,
    control: &Control,
) -> CResult<Vec<ShigureMultiLiftLawDecl>, E> {
    let mut seen = HashSet::new();
    let mut out = Vec::with_capacity(raw_laws.len());
    for l in raw_laws {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !seen.insert(l.name.name.as_str()) {
            return duplicate(
                l.name.span,
                format!("duplicate law `{}` in {context}", l.name.name),
            );
        }
        check_poly_vars(&l.poly, allowed, l.span, context, control)?;
        check_poly_literals(
            &l.poly,
            LiteralDomainRule::Exact(coeff_domain),
            l.span,
            control,
        )?;
        out.push(ShigureMultiLiftLawDecl {
            name: l.name.name.clone(),
            poly: l.poly.clone(),
            span: l.span,
        });
    }
    Ok(out)
}

fn check_full_coord_map<E: InputError>(
    entries: &[(Ident, RawMemberCoordValue, Span)],
    expected_vars: &[String],
    expected_set: &HashSet<&str>,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    block_span: Span,
    context: &str,
    control: &Control,
) -> CResult<BTreeMap<String, crate::law::shigure::ast_phase3::ShigureMemberCoordValue>, E> {
    let mut values = BTreeMap::new();
    for (v, val, vspan) in entries {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !expected_set.contains(v.name.as_str()) {
            return reference(
                v.span,
                format!("unknown variable `{}` in {context}", v.name),
            );
        }
        if values.contains_key(&v.name) {
            return duplicate(
                v.span,
                format!("duplicate assignment to `{}` in {context}", v.name),
            );
        }
        values.insert(
            v.name.clone(),
            check_member_coord_value(val, coord_ctx, *vspan)?,
        );
    }
    for v in expected_vars {
        if !values.contains_key(v) {
            return p4_type_err(
                block_span,
                format!("{context} missing assignment for variable `{v}`"),
            );
        }
    }
    Ok(values)
}

fn check_triple_lift<E: InputError>(
    raw: &RawMultiLiftTripleSpec,
    coord_names: &HashSet<String>,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    coeff_domain: &ShigureCoeffDomain,
    control: &Control,
) -> CResult<ShigureMultiLiftTripleSpec, E> {
    let context = "`shigure multi_lift` `triple_lift`";
    let (vars, _) =
        check_unique_ident_list(raw.vars.as_ref(), false, "`triple_lift` vars", raw.span)?;
    for v in &vars {
        if coord_names.contains(v) {
            return duplicate(raw.span, format!("var `{v}` conflicts with `coord` `{v}`"));
        }
    }
    let var_set: HashSet<&str> = vars.iter().map(String::as_str).collect();
    let mut allowed: HashSet<&str> = var_set.clone();
    for c in coord_names {
        allowed.insert(c.as_str());
    }
    let laws = check_laws_vec(&raw.laws, coeff_domain, &allowed, context, control)?;

    let Some((bp_entries, bp_span)) = &raw.base_point else {
        return p4_type_err(raw.span, "`triple_lift` requires a `base_point` block");
    };
    let base_point = check_full_coord_map(
        bp_entries,
        &vars,
        &var_set,
        coord_ctx,
        *bp_span,
        "`triple_lift` `base_point`",
        control,
    )?;

    if raw.directions.len() < 2 {
        return p4_type_err(
            raw.span,
            "`triple_lift` requires at least two `direction` blocks",
        );
    }
    let mut seen_dirs = HashSet::new();
    let mut directions = Vec::with_capacity(raw.directions.len());
    for d in &raw.directions {
        if !seen_dirs.insert(d.id.name.as_str()) {
            return duplicate(d.id.span, format!("duplicate direction `{}`", d.id.name));
        }
        let d_ctx = format!("`triple_lift` direction `{}`", d.id.name);
        let values = check_full_coord_map(
            &d.values, &vars, &var_set, coord_ctx, d.span, &d_ctx, control,
        )?;
        directions.push(ShigureMultiLiftNamedVec {
            id: d.id.name.clone(),
            values,
            span: d.span,
        });
    }

    Ok(ShigureMultiLiftTripleSpec {
        vars,
        laws,
        base_point,
        directions,
        span: raw.span,
    })
}

fn check_overlap<E: InputError>(
    raw: &RawMultiLiftOverlapSpec,
    control: &Control,
) -> CResult<ShigureMultiLiftOverlapSpec, E> {
    let context = "`nonabelian_overlap`";
    let (elements, el_span) = check_unique_ident_list(
        raw.elements.as_ref(),
        false,
        "`nonabelian_overlap` elements",
        raw.span,
    )?;
    let elem_idx: HashMap<&str, usize> = elements
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let g_len = elements.len();

    let Some((id_ident, _)) = &raw.identity else {
        return p4_type_err(raw.span, format!("{context} requires `identity`"));
    };
    let Some(&identity) = elem_idx.get(id_ident.name.as_str()) else {
        return reference(
            id_ident.span,
            format!("unknown identity element `{}` in {context}", id_ident.name),
        );
    };

    let Some((raw_rows, mt_span)) = &raw.mul_table else {
        return p4_type_err(raw.span, format!("{context} requires `mul_table`"));
    };
    if raw_rows.len() != g_len {
        return p4_type_err(
            *mt_span,
            format!(
                "`mul_table` row count {} does not match |G| = {g_len}",
                raw_rows.len()
            ),
        );
    }
    let mut mul_table = Vec::with_capacity(g_len);
    for (r_idx, (row, rspan)) in raw_rows.iter().enumerate() {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if row.len() != g_len {
            return p4_type_err(
                *rspan,
                format!(
                    "`mul_table` row {r_idx} length {} does not match |G| = {g_len}",
                    row.len()
                ),
            );
        }
        let mut idx_row = Vec::with_capacity(g_len);
        for tok in row {
            let Some(&idx) = elem_idx.get(tok.name.as_str()) else {
                return reference(
                    tok.span,
                    format!("unknown element `{}` in `mul_table`", tok.name),
                );
            };
            idx_row.push(idx);
        }
        mul_table.push(idx_row);
    }

    // 群公理の厳密検査（単位元・逆元存在・結合律）
    for a in 0..g_len {
        if mul_table[identity][a] != a || mul_table[a][identity] != a {
            return p4_type_err(
                *mt_span,
                format!(
                    "`mul_table` violates identity axiom for element `{}`",
                    elements[a]
                ),
            );
        }
        let inv_count = (0..g_len)
            .filter(|&b| mul_table[a][b] == identity && mul_table[b][a] == identity)
            .count();
        if inv_count != 1 {
            return p4_type_err(
                *mt_span,
                format!(
                    "`mul_table` lacks a unique two-sided inverse for `{}`",
                    elements[a]
                ),
            );
        }
    }
    for (a, row_a) in mul_table.iter().enumerate() {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        for (b, &ab) in row_a.iter().enumerate() {
            for c in 0..g_len {
                let lhs = mul_table[ab][c];
                let rhs = mul_table[a][mul_table[b][c]];
                if lhs != rhs {
                    return p4_type_err(
                        *mt_span,
                        format!(
                            "`mul_table` violates associativity for ({}, {}, {})",
                            elements[a], elements[b], elements[c]
                        ),
                    );
                }
            }
        }
    }

    let (patches, p_span) = check_unique_ident_list(
        raw.patches.as_ref(),
        false,
        "`nonabelian_overlap` patches",
        raw.span,
    )?;
    if patches.len() < 3 {
        return p4_type_err(
            p_span,
            "`nonabelian_overlap` requires at least three patches",
        );
    }
    let patch_idx: HashMap<&str, usize> = patches
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let check_pair = |i: &Ident, j: &Ident, span: Span, label: &str| -> CResult<(), E> {
        let Some(&pi) = patch_idx.get(i.name.as_str()) else {
            return reference(i.span, format!("unknown patch `{}` in {label}", i.name));
        };
        let Some(&pj) = patch_idx.get(j.name.as_str()) else {
            return reference(j.span, format!("unknown patch `{}` in {label}", j.name));
        };
        if pi >= pj {
            return p4_type_err(
                span,
                format!(
                    "{label} must use strictly increasing patch order (got `({}, {})`)",
                    i.name, j.name
                ),
            );
        }
        Ok(())
    };

    let mut seen_trans = HashSet::new();
    let mut transitions = Vec::with_capacity(raw.transitions.len());
    for t in &raw.transitions {
        check_pair(&t.i, &t.j, t.span, "`transition`")?;
        if !seen_trans.insert((t.i.name.as_str(), t.j.name.as_str())) {
            return duplicate(
                t.span,
                format!("duplicate `transition` ({}, {})", t.i.name, t.j.name),
            );
        }
        let Some(&eidx) = elem_idx.get(t.elem.name.as_str()) else {
            return reference(
                t.elem.span,
                format!("unknown element `{}` in `transition`", t.elem.name),
            );
        };
        transitions.push(ShigureMultiLiftTransition {
            i: t.i.name.clone(),
            j: t.j.name.clone(),
            elem: eidx,
            span: t.span,
        });
    }

    let mut seen_allowed = HashSet::new();
    let mut allowed = Vec::with_capacity(raw.allowed.len());
    for a in &raw.allowed {
        check_pair(&a.i, &a.j, a.span, "`allowed`")?;
        if !seen_allowed.insert((a.i.name.as_str(), a.j.name.as_str())) {
            return duplicate(
                a.span,
                format!("duplicate `allowed` ({}, {})", a.i.name, a.j.name),
            );
        }
        let mut seen_el = HashSet::new();
        let mut elems = Vec::with_capacity(a.elems.len());
        for tok in &a.elems {
            if !seen_el.insert(tok.name.as_str()) {
                return duplicate(
                    tok.span,
                    format!("duplicate element `{}` in `allowed`", tok.name),
                );
            }
            let Some(&eidx) = elem_idx.get(tok.name.as_str()) else {
                return reference(
                    tok.span,
                    format!("unknown element `{}` in `allowed`", tok.name),
                );
            };
            elems.push(eidx);
        }
        allowed.push(ShigureMultiLiftAllowed {
            i: a.i.name.clone(),
            j: a.j.name.clone(),
            elems,
            span: a.span,
        });
    }

    let mut seen_psi = HashSet::new();
    let mut psis = Vec::with_capacity(raw.psis.len());
    for p in &raw.psis {
        check_pair(&p.i, &p.j, p.span, "`psi`")?;
        if !seen_psi.insert((p.i.name.as_str(), p.j.name.as_str())) {
            return duplicate(
                p.span,
                format!("duplicate `psi` ({}, {})", p.i.name, p.j.name),
            );
        }
        let mut mapping: Vec<Option<usize>> = vec![None; g_len];
        for (lhs, rhs, mspan) in &p.map {
            let Some(&l_idx) = elem_idx.get(lhs.name.as_str()) else {
                return reference(lhs.span, format!("unknown element `{}` in `psi`", lhs.name));
            };
            let Some(&r_idx) = elem_idx.get(rhs.name.as_str()) else {
                return reference(rhs.span, format!("unknown element `{}` in `psi`", rhs.name));
            };
            if mapping[l_idx].is_some() {
                return duplicate(
                    *mspan,
                    format!("duplicate mapping for `{}` in `psi`", lhs.name),
                );
            }
            mapping[l_idx] = Some(r_idx);
        }
        let mut resolved = Vec::with_capacity(g_len);
        let mut images = HashSet::new();
        for (a, opt_img) in mapping.into_iter().enumerate() {
            let Some(img) = opt_img else {
                return p4_type_err(
                    p.span,
                    format!("`psi` missing mapping for `{}`", elements[a]),
                );
            };
            if !images.insert(img) {
                return p4_type_err(p.span, "`psi` is not bijective (cannot be an automorphism)");
            }
            resolved.push(img);
        }
        for a in 0..g_len {
            for b in 0..g_len {
                if resolved[mul_table[a][b]] != mul_table[resolved[a]][resolved[b]] {
                    return p4_type_err(
                        p.span,
                        format!(
                            "`psi` ({}, {}) fails group homomorphism property at ({}, {})",
                            p.i.name, p.j.name, elements[a], elements[b]
                        ),
                    );
                }
            }
        }
        psis.push(ShigureMultiLiftPsi {
            i: p.i.name.clone(),
            j: p.j.name.clone(),
            map: resolved,
            span: p.span,
        });
    }

    let mut seen_cocycle = HashSet::new();
    let mut cocycles = Vec::with_capacity(raw.cocycles.len());
    for c in &raw.cocycles {
        let Some(&pi) = patch_idx.get(c.i.name.as_str()) else {
            return reference(
                c.i.span,
                format!("unknown patch `{}` in `cocycle`", c.i.name),
            );
        };
        let Some(&pj) = patch_idx.get(c.j.name.as_str()) else {
            return reference(
                c.j.span,
                format!("unknown patch `{}` in `cocycle`", c.j.name),
            );
        };
        let Some(&pk) = patch_idx.get(c.k.name.as_str()) else {
            return reference(
                c.k.span,
                format!("unknown patch `{}` in `cocycle`", c.k.name),
            );
        };
        if !(pi < pj && pj < pk) {
            return p4_type_err(
                c.span,
                format!(
                    "`cocycle` requires strictly increasing patch order (got `({}, {}, {})`)",
                    c.i.name, c.j.name, c.k.name
                ),
            );
        }
        if !seen_cocycle.insert((c.i.name.as_str(), c.j.name.as_str(), c.k.name.as_str())) {
            return duplicate(
                c.span,
                format!(
                    "duplicate `cocycle` ({}, {}, {})",
                    c.i.name, c.j.name, c.k.name
                ),
            );
        }
        let Some(&eidx) = elem_idx.get(c.elem.name.as_str()) else {
            return reference(
                c.elem.span,
                format!("unknown element `{}` in `cocycle`", c.elem.name),
            );
        };
        cocycles.push(ShigureMultiLiftCocycle {
            i: c.i.name.clone(),
            j: c.j.name.clone(),
            k: c.k.name.clone(),
            elem: eidx,
            span: c.span,
        });
    }

    let pair_count = patches.len() * (patches.len() - 1) / 2;
    let triple_count = patches.len() * (patches.len() - 1) * patches.len().saturating_sub(2) / 6;
    if !transitions.is_empty() {
        if !psis.is_empty() || !cocycles.is_empty() {
            return p4_type_err(
                el_span,
                "`nonabelian_overlap` cannot mix `transition` with explicit `psi` or `cocycle`",
            );
        }
        if transitions.len() != pair_count {
            return p4_type_err(
                raw.span,
                format!("`transition` must be specified for all {pair_count} patch pairs (i < j)"),
            );
        }
    } else if psis.len() != pair_count || cocycles.len() != triple_count {
        return p4_type_err(
            raw.span,
            format!(
                "`nonabelian_overlap` without `transition` requires all {pair_count} `psi(i,j)` and {triple_count} `cocycle(i,j,k)` entries"
            ),
        );
    }

    Ok(ShigureMultiLiftOverlapSpec {
        elements,
        identity,
        mul_table,
        patches,
        effective_descent: raw.effective_descent.unwrap_or(true),
        transitions,
        allowed,
        psis,
        cocycles,
        span: raw.span,
    })
}

fn check_future_req<E: InputError>(
    raw: &RawMultiLiftFutureReqSpec,
    coord_names: &HashSet<String>,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    coeff_domain: &ShigureCoeffDomain,
    control: &Control,
) -> CResult<ShigureMultiLiftFutureReqSpec, E> {
    let context = "`shigure multi_lift` `future_req`";
    let (internal_vars, _) = check_unique_ident_list(
        raw.internal_vars.as_ref(),
        false,
        "`future_req` internal_vars",
        raw.span,
    )?;
    let req_vars = match &raw.req_vars {
        Some(rv) => check_unique_ident_list(Some(rv), true, "`future_req` req_vars", raw.span)?.0,
        None => Vec::new(),
    };
    let int_set: HashSet<&str> = internal_vars.iter().map(String::as_str).collect();
    let req_set: HashSet<&str> = req_vars.iter().map(String::as_str).collect();
    for rv in &req_vars {
        if int_set.contains(rv.as_str()) {
            return duplicate(
                raw.span,
                format!("variable `{rv}` in both `req_vars` and `internal_vars`"),
            );
        }
    }
    let mut all_vars: Vec<String> = Vec::with_capacity(req_vars.len() + internal_vars.len());
    all_vars.extend(req_vars.iter().cloned());
    all_vars.extend(internal_vars.iter().cloned());
    let all_var_set: HashSet<&str> = all_vars.iter().map(String::as_str).collect();
    for v in &all_vars {
        if coord_names.contains(v) {
            return duplicate(raw.span, format!("var `{v}` conflicts with `coord` `{v}`"));
        }
    }
    let mut poly_allowed = all_var_set.clone();
    for c in coord_names {
        poly_allowed.insert(c.as_str());
    }
    let laws = check_laws_vec(&raw.laws, coeff_domain, &poly_allowed, context, control)?;

    if raw.candidates.is_empty() {
        return p4_type_err(raw.span, "`future_req` requires at least one `candidate`");
    }
    let mut seen_cand = HashSet::new();
    let mut candidates = Vec::with_capacity(raw.candidates.len());
    for c in &raw.candidates {
        if !seen_cand.insert(c.id.name.as_str()) {
            return duplicate(c.id.span, format!("duplicate candidate `{}`", c.id.name));
        }
        let values = check_full_coord_map(
            &c.values,
            &all_vars,
            &all_var_set,
            coord_ctx,
            c.span,
            "`future_req` `candidate`",
            control,
        )?;
        candidates.push(ShigureMultiLiftNamedVec {
            id: c.id.name.clone(),
            values,
            span: c.span,
        });
    }

    let mut seen_req = HashSet::new();
    let mut requirements = Vec::with_capacity(raw.requirements.len());
    for r in &raw.requirements {
        if !seen_req.insert(r.id.name.as_str()) {
            return duplicate(r.id.span, format!("duplicate requirement `{}`", r.id.name));
        }
        let values = check_full_coord_map(
            &r.values,
            &req_vars,
            &req_set,
            coord_ctx,
            r.span,
            "`future_req` `requirement`",
            control,
        )?;
        requirements.push(ShigureMultiLiftNamedVec {
            id: r.id.name.clone(),
            values,
            span: r.span,
        });
    }

    let mut seen_tc = HashSet::new();
    let mut theory_comparisons = Vec::with_capacity(raw.theory_comparisons.len());
    for tc in &raw.theory_comparisons {
        if !seen_tc.insert(tc.name.name.as_str()) {
            return duplicate(
                tc.name.span,
                format!("duplicate theory_comparison `{}`", tc.name.name),
            );
        }
        if tc.extra_laws.is_empty() {
            return p4_type_err(
                tc.span,
                "`theory_comparison` requires at least one `extra_law`",
            );
        }
        let extra_laws = check_laws_vec(
            &tc.extra_laws,
            coeff_domain,
            &poly_allowed,
            "`future_req` `theory_comparison`",
            control,
        )?;
        theory_comparisons.push(ShigureMultiLiftTheoryComp {
            name: tc.name.name.clone(),
            extra_laws,
            span: tc.span,
        });
    }

    Ok(ShigureMultiLiftFutureReqSpec {
        req_vars,
        internal_vars,
        laws,
        base_ring_contrast: raw.base_ring_contrast.clone(),
        candidates,
        requirements,
        theory_comparisons,
        span: raw.span,
    })
}

#[cfg(test)]
mod tests {
    use crate::definition::{CheckedDefinitions, check_definitions};
    use crate::law::check_law;

    fn sample_defs() -> (CheckedDefinitions, String) {
        let json = r#"{
          "format": "archsig.atom-definition/1",
          "semantics": "archsig/0.6.0",
          "vocabularies": [{
            "semantics": "archsig/0.6.0",
            "namespace": "M",
            "version": "1",
            "dependencies": [],
            "declarations": [{
              "kind": "entity",
              "name": "M.Sys",
              "meaning": "Ch.12 test entity.",
              "parameters": [],
              "fields": [{ "name": "k", "type": "Q", "meaning": "Param." }],
              "alignments": []
            }]
          }]
        }"#;
        let defs = check_definitions(&[("def", json.as_bytes())]).unwrap();
        let digest = defs.vocabularies()["M"].digest.clone();
        (defs, digest)
    }

    fn wrap(digest: &str, body: &str) -> String {
        format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Ch12R {{
  use vocabulary M version "1" digest "{digest}";
  {body}
}}"#
        )
    }

    #[test]
    fn ch12_parses_and_checks_triple_overlap_and_future_req() {
        let (defs, digest) = sample_defs();
        let law = wrap(
            &digest,
            r#"
  shigure multi_lift Ex1217 {
    domain Q;
    origin static_analysis "src/mod.rs";
    triple_lift {
      vars [x1, x2, x3, y];
      law cubic: x1 * x2 * x3 - pow(y, 2) = 0;
      base_point { x1 = 0; x2 = 0; x3 = 0; y = 0; }
      direction v1 { x1 = -1; x2 = 0; x3 = 0; y = 0; }
      direction v2 { x1 = 0; x2 = 1; x3 = 0; y = 0; }
      direction v3 { x1 = 0; x2 = 0; x3 = 1; y = 0; }
    }
    nonabelian_overlap {
      elements [e, r, s];
      identity e;
      mul_table [[e, r, s], [r, s, e], [s, e, r]];
      patches [U0, U1, U2];
      effective_descent = true;
      transition (U0, U1) = r;
      transition (U0, U2) = s;
      transition (U1, U2) = r;
    }
    future_req {
      req_vars [t];
      internal_vars [x, y];
      law prod: x * y - t = 0;
      candidate c_good { t = 0; x = 1; y = 0; }
      requirement dr { t = 1; }
      theory_comparison stricter { extra_law y0: y = 0; }
    }
  }
"#,
        );
        let checked = check_law(law.as_bytes(), &defs).expect("valid ch12 multi_lift");
        let task = &checked.shigure().multi_lift_tasks["Ch12R.Ex1217"];
        assert!(task.triple_lift.is_some());
        assert!(task.nonabelian_overlap.is_some());
        assert!(task.future_req.is_some());
    }

    #[test]
    fn ch12_rejects_bad_group_non_automorphism_and_conclusion_injection() {
        let (defs, digest) = sample_defs();
        for bad in [
            // Invalid group (not associative / wrong row)
            r#"shigure multi_lift BadG {
                origin static_analysis "a.rs";
                nonabelian_overlap {
                  elements [e, a, b];
                  identity e;
                  mul_table [[e, a, b], [a, a, e], [b, e, a]];
                  patches [U0, U1];
                  transition (U0, U1) = a;
                }
            }"#,
            // Fewer than 3 patches in nonabelian_overlap (law.md requires >= 3)
            r#"shigure multi_lift BadTwoPatches {
                origin static_analysis "a.rs";
                nonabelian_overlap {
                  elements [e, r, s];
                  identity e;
                  mul_table [[e, r, s], [r, s, e], [s, e, r]];
                  patches [U0, U1];
                  transition (U0, U1) = r;
                }
            }"#,
            // Non-automorphism psi on Z/3Z (r -> s fails identity or hom, wait swap r<->s IS auto, swap e<->r fails!)
            r#"shigure multi_lift BadPsi {
                origin static_analysis "a.rs";
                nonabelian_overlap {
                  elements [e, r, s];
                  identity e;
                  mul_table [[e, r, s], [r, s, e], [s, e, r]];
                  patches [U0, U1, U2];
                  psi (U0, U1) { e -> r; r -> e; s -> s; }
                  psi (U0, U2) { e -> e; r -> r; s -> s; }
                  psi (U1, U2) { e -> e; r -> r; s -> s; }
                  cocycle (U0, U1, U2) = e;
                }
            }"#,
            // Conclusion injection in var / clause position
            r#"shigure multi_lift BadInj1 {
                origin static_analysis "a.rs";
                triple_lift {
                  vars [mixed_obstruction];
                  base_point { mixed_obstruction = 0; }
                  direction v1 { mixed_obstruction = 1; }
                  direction v2 { mixed_obstruction = 0; }
                }
            }"#,
            r#"shigure multi_lift BadInj2 {
                origin static_analysis "a.rs";
                future_req {
                  internal_vars [x];
                  fitting_minors;
                }
            }"#,
        ] {
            let src = wrap(&digest, bad);
            assert!(
                check_law(src.as_bytes(), &defs).is_err(),
                "expected rejection for:\n{bad}"
            );
        }
    }
}
