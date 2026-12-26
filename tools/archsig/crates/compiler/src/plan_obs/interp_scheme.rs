//! Stage B-4 `plan-obs --interpretation`: パラメータ付き分岐族およびスカラー変数付き `change` の
//! `PolynomialScheme` 低下（Chevalley 4 領域分類・代数閉包記号頑健性向け）。

use crate::plan_obs::interp_candidates::{build_base_and_candidates, build_base_coords_and_pi};
use crate::plan_obs::interp_lower::{
    BuildFamilyInput, BuiltInterpFamily, InterpLowerStop, ir_value_to_scalar,
    is_change_param_entity, resolve_entity_type_name,
};
use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, expr_to_poly, int_to_scalar, provenance_to_source_ref,
};
use archsig_eval::{EvalError, SlotKey};
use archsig_ir::model::{FieldState, IrValue};
use archsig_ir::{
    BinaryOp, CheckedBranchVal, IrChangeClause, TypedExpr, TypedExprKind, UnaryOp, UndeterminedCode,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::change::NamedPoly;
use archsig_shigure::ir::family::{
    CandidateFamilySpec, CandidateSpace, FamilySpec, GoodnessSpec, RealizationFamilySpec,
    RealizationSpace,
};
use archsig_shigure::ir::provenance::{MathClause, Provenance, SourceRef};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::{BigInt, BigUint};
use std::collections::{BTreeMap, BTreeSet};

const MAX_PARAMETRIC_BRANCHES: usize = 4;

pub(crate) struct SchemeFamilyArgs<'a> {
    pub inp: &'a BuildFamilyInput<'a>,
    pub b_coords: &'a [(String, ScalarLit)],
    pub known_map: &'a BTreeMap<String, ScalarLit>,
    pub missing_in_snap: &'a BTreeMap<String, (String, String)>,
    pub field_types: &'a BTreeMap<String, ResolvedType>,
    pub branch_coords: &'a BTreeSet<String>,
    pub allowed_change_coords: &'a BTreeSet<String>,
    pub zero: &'a ScalarLit,
    pub default_origin: &'a SourceRef,
}

pub(crate) fn build_scheme_interp_family(
    args: SchemeFamilyArgs<'_>,
) -> Result<BuiltInterpFamily, InterpLowerStop> {
    let SchemeFamilyArgs {
        inp,
        b_coords,
        known_map,
        missing_in_snap,
        field_types,
        branch_coords,
        allowed_change_coords,
        zero,
        default_origin,
    } = args;

    let branch_count = inp.interp.branches.len();
    if branch_count == 0 {
        return Err(InterpLowerStop::EmptyFiber(format!(
            "interpretation `{}` has zero branches",
            inp.interp.id
        )));
    }
    if branch_count > MAX_PARAMETRIC_BRANCHES {
        return Err(stop_app(format!(
            "parametric interpretation `{}` has {branch_count} branches (exceeds max {MAX_PARAMETRIC_BRANCHES})",
            inp.interp.id
        )));
    }
    if let CoeffDomain::Fp(p) = inp.domain
        && branch_count > 1
        && BigUint::from(branch_count) > *p
    {
        return Err(stop_app(format!(
            "parametric multi-branch encoding requires prime modulus >= {branch_count}, found `Fp({p})`"
        )));
    }

    let (u_vars, real_eqs, real_invs) = build_realization_scheme(&RealSchemeArgs {
        inp,
        known_map,
        missing_in_snap,
        field_types,
        branch_coords,
    })?;

    let real_origin = inp
        .interp
        .branch_origins
        .first()
        .map(|(_, p)| provenance_to_source_ref(p))
        .unwrap_or_else(|| default_origin.clone());

    let has_scalar_change = inp.change.is_some_and(|ch| {
        ch.params
            .iter()
            .any(|(_, ty)| scalar_ty_matches_domain(ty, inp.domain).is_some())
    });
    if let Some(ch) = inp.change
        && !has_scalar_change
        && ch.params.iter().any(|(_, ty)| !is_change_param_entity(ty))
    {
        return Err(stop_app(format!(
            "change `{}` binds parameter type incompatible with domain `{}`",
            ch.qname, inp.domain
        )));
    }

    let branch_assigned_all = collect_all_branches_assigned(inp.interp);
    let mut post_override_exprs: BTreeMap<String, PolyExpr> = BTreeMap::new();
    let mut extra_good_invs: Vec<NamedPoly> = Vec::new();
    let (b_vars, base_value, reading_q, c_vars, pi, cand_space) = if has_scalar_change {
        let built_pc = build_parametric_candidates(
            &SchemeFamilyArgs {
                inp,
                b_coords,
                known_map,
                missing_in_snap,
                field_types,
                branch_coords,
                allowed_change_coords,
                zero,
                default_origin,
            },
            &branch_assigned_all,
        )?;
        post_override_exprs = built_pc.post_override_exprs;
        extra_good_invs = built_pc.extra_good_invs;
        (
            built_pc.b_vars,
            built_pc.base_value,
            built_pc.reading_q,
            built_pc.c_vars,
            built_pc.pi,
            built_pc.cand_space,
        )
    } else {
        let base_cands = build_base_and_candidates(
            inp,
            b_coords,
            known_map,
            missing_in_snap,
            field_types,
            zero,
            default_origin,
        )?;
        (
            base_cands.b_vars,
            base_cands.base_value,
            base_cands.reading_q,
            base_cands.c_vars,
            base_cands.pi,
            CandidateSpace::FiniteMembers(base_cands.cand_members),
        )
    };

    for cv in &c_vars {
        if u_vars.contains(cv) {
            return Err(stop_app(format!(
                "variable collision between realization and candidate coord `{cv}`"
            )));
        }
    }

    let mut uc_set: BTreeSet<String> = u_vars.iter().cloned().collect();
    uc_set.extend(c_vars.iter().cloned());

    let (good_eqs, mut good_invs) = lower_target_goodness_scheme(
        inp,
        branch_coords,
        allowed_change_coords,
        known_map,
        &post_override_exprs,
        &uc_set,
    )?;
    verify_polys_use_only(&extra_good_invs, &uc_set, "goodness invertible")?;
    good_invs.extend(extra_good_invs);

    let obs_decls = crate::plan_obs::interp_candidates::build_candidate_observations(
        inp.ir,
        inp.snap,
        inp.domain,
        branch_coords,
        known_map,
        default_origin,
    )?;

    let mut prov = Provenance::new(
        inp.ir
            .object_model
            .origins
            .values()
            .map(provenance_to_source_ref)
            .collect(),
        vec![
            MathClause::AatCh18Thm18Dot3,
            MathClause::AatCh18Prop18Dot9,
            MathClause::G141D6,
            MathClause::G141D7,
        ],
    );
    if prov.origins.is_empty() {
        prov.origins.push(default_origin.clone());
    }

    let family = FamilySpec {
        name: format!("interp_{}", inp.interp.id),
        coeff_domain: inp.domain.clone(),
        realizations: RealizationFamilySpec {
            name: format!("real_{}", inp.interp.id),
            u_vars,
            b_vars,
            reading_q,
            space: RealizationSpace::PolynomialScheme {
                equations: real_eqs,
                invertibles: real_invs,
                is_raw_candidate: false,
                origin: real_origin,
            },
        },
        candidates: CandidateFamilySpec {
            name: format!("cand_{}", inp.interp.id),
            c_vars,
            pi,
            space: cand_space,
        },
        goodness: GoodnessSpec::Direct {
            equations: good_eqs,
            invertibles: good_invs,
            preservation: None,
            raw_sequence: None,
        },
        reading_comparison: None,
        provenance: prov.clone(),
    };

    Ok(BuiltInterpFamily {
        family,
        base_value,
        obs_decls,
        provenance: prov,
        empty_fiber: false,
        is_polynomial_scheme: true,
    })
}

struct RealSchemeArgs<'a> {
    inp: &'a BuildFamilyInput<'a>,
    known_map: &'a BTreeMap<String, ScalarLit>,
    missing_in_snap: &'a BTreeMap<String, (String, String)>,
    field_types: &'a BTreeMap<String, ResolvedType>,
    branch_coords: &'a BTreeSet<String>,
}

type BuiltRealScheme = (Vec<String>, Vec<NamedPoly>, Vec<NamedPoly>);

fn build_realization_scheme(args: &RealSchemeArgs<'_>) -> Result<BuiltRealScheme, InterpLowerStop> {
    let RealSchemeArgs {
        inp,
        known_map,
        missing_in_snap,
        field_types,
        branch_coords,
    } = *args;
    let m = inp.interp.branches.len();
    let mut u_vars: Vec<String> = branch_coords.iter().cloned().collect();
    let mut per_branch_param_maps: Vec<BTreeMap<String, String>> = Vec::with_capacity(m);
    let mut bool_u_syms: Vec<String> = Vec::new();

    for br in &inp.interp.branches {
        let mut pmap = BTreeMap::new();
        for (pname, pty) in &br.params {
            if !scalar_ty_matches_domain(pty, inp.domain).unwrap_or(false) {
                return Err(stop_app(format!(
                    "branch `{}` parameter `{pname}` type `{pty:?}` is incompatible with domain `{}`",
                    br.id, inp.domain
                )));
            }
            let sym = if m == 1 {
                format!("p:{pname}")
            } else {
                format!("p:{}:{pname}", br.id)
            };
            if u_vars.contains(&sym) {
                return Err(stop_app(format!("duplicate parametric coordinate `{sym}`")));
            }
            if matches!(pty, ResolvedType::Bool) {
                bool_u_syms.push(sym.clone());
            }
            u_vars.push(sym.clone());
            pmap.insert(pname.clone(), sym);
        }
        per_branch_param_maps.push(pmap);
    }

    if m > 1 {
        u_vars.push("__branch_sel".to_owned());
    }
    if u_vars.is_empty() {
        return Err(stop_app(format!(
            "interpretation `{}` has zero scalar coordinates",
            inp.interp.id
        )));
    }

    let mut real_eqs = Vec::new();
    let mut real_invs = Vec::new();

    for sym in &bool_u_syms {
        real_eqs.push(NamedPoly::new(
            format!("bool_param:{sym}"),
            bool_domain_poly(sym, inp.domain)?,
        ));
    }

    for (coord, lit) in known_map {
        real_eqs.push(NamedPoly::new(
            format!("known:{coord}"),
            PolyExpr::diff(
                PolyExpr::ParamVar(coord.clone()),
                PolyExpr::Const(lit.clone()),
            ),
        ));
    }

    if m > 1 {
        let sel = PolyExpr::ParamVar("__branch_sel".to_owned());
        let mut sel_poly = PolyExpr::Const(try_scalar_int(1, inp.domain)?);
        for idx in 0..m {
            let term = PolyExpr::diff(
                sel.clone(),
                PolyExpr::Const(try_scalar_int(idx as i64, inp.domain)?),
            );
            sel_poly = PolyExpr::prod(sel_poly, term);
        }
        real_eqs.push(NamedPoly::new("branch_selector_enum", sel_poly));
    }

    for (b_idx, (br, pmap)) in inp
        .interp
        .branches
        .iter()
        .zip(&per_branch_param_maps)
        .enumerate()
    {
        let mut assigned_coords = BTreeSet::new();
        let mut br_eqs: Vec<(String, PolyExpr)> = Vec::new();
        let mut br_invs: Vec<(String, PolyExpr)> = Vec::new();

        let mut var_polys = BTreeMap::new();
        for (pname, sym) in pmap {
            var_polys.insert(pname.clone(), PolyExpr::ParamVar(sym.clone()));
        }
        let env = PolyLowerEnv {
            ir: inp.ir,
            snapshot_id: Some(inp.snap_id),
            domain: inp.domain.clone(),
            var_polys,
            entity_params: BTreeSet::new(),
            field_vars: BTreeMap::new(),
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };

        for (a_idx, (s, f, bv, _, _)) in br.assigns.iter().enumerate() {
            let coord = format!("{s}.{f}");
            if !field_types.contains_key(&coord) {
                return Err(stop_app(format!(
                    "branch `{}` assigns non-scalar field `{coord}` in parametric scheme",
                    br.id
                )));
            }
            if !assigned_coords.insert(coord.clone()) {
                return Err(stop_app(format!(
                    "branch `{}` assigns coordinate `{coord}` more than once",
                    br.id
                )));
            }
            let rhs = branch_val_to_poly(bv, inp.domain, pmap, &env, inp.snap_id)?;
            br_eqs.push((
                format!("{}:{coord}:{a_idx}", br.id),
                PolyExpr::diff(PolyExpr::ParamVar(coord), rhs),
            ));
        }

        let mut missing_slots = BTreeSet::new();
        for coord in branch_coords {
            if known_map.contains_key(coord) || assigned_coords.contains(coord) {
                continue;
            }
            if let Some((su, fl)) = missing_in_snap.get(coord) {
                missing_slots.insert(SlotKey::new(inp.snap_id, su, fl));
            } else {
                return Err(stop_app(format!(
                    "branch `{}` leaves coordinate `{coord}` unbound",
                    br.id
                )));
            }
        }
        if !missing_slots.is_empty() {
            return Err(InterpLowerStop::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                limit_info: None,
                missing_slots,
                detail: format!("branch `{}` leaves snapshot slots unobserved", br.id),
            });
        }

        if let Some(where_expr) = &br.where_expr {
            let mut weqs = Vec::new();
            let mut winvs = Vec::new();
            formula_to_poly_eqs_and_invs(where_expr, &env, &mut weqs, &mut winvs)
                .map_err(|e| poly_err_to_interp_stop(e, inp.snap_id))?;
            check_poly_unobserved(&weqs, inp.snap_id)?;
            check_poly_unobserved(&winvs, inp.snap_id)?;
            for (w_idx, p) in weqs.into_iter().enumerate() {
                br_eqs.push((format!("{}:where_eq:{w_idx}", br.id), p));
            }
            for (w_idx, p) in winvs.into_iter().enumerate() {
                br_invs.push((format!("{}:where_inv:{w_idx}", br.id), p));
            }
        }

        if m == 1 {
            for (name, p) in br_eqs {
                real_eqs.push(NamedPoly::new(name, p));
            }
            for (name, p) in br_invs {
                real_invs.push(NamedPoly::new(name, p));
            }
        } else {
            let sel = PolyExpr::ParamVar("__branch_sel".to_owned());
            let sel_minus_i = PolyExpr::diff(
                sel.clone(),
                PolyExpr::Const(try_scalar_int(b_idx as i64, inp.domain)?),
            );
            for p_sym in pmap.values() {
                real_eqs.push(NamedPoly::new(
                    format!("pin_unused:{}:{p_sym}", br.id),
                    PolyExpr::prod(sel_minus_i.clone(), PolyExpr::ParamVar(p_sym.clone())),
                ));
            }
            let mut lagrange = PolyExpr::Const(try_scalar_int(1, inp.domain)?);
            for j in 0..m {
                if j != b_idx {
                    let term = PolyExpr::diff(
                        sel.clone(),
                        PolyExpr::Const(try_scalar_int(j as i64, inp.domain)?),
                    );
                    lagrange = PolyExpr::prod(lagrange, term);
                }
            }
            for (name, p) in br_eqs {
                real_eqs.push(NamedPoly::new(name, PolyExpr::prod(lagrange.clone(), p)));
            }
            for (name, g) in br_invs {
                real_invs.push(NamedPoly::new(
                    name,
                    PolyExpr::sum(sel_minus_i.clone(), PolyExpr::prod(lagrange.clone(), g)),
                ));
            }
        }
    }

    let u_set: BTreeSet<String> = u_vars.iter().cloned().collect();
    verify_polys_use_only(&real_eqs, &u_set, "realization equation")?;
    verify_polys_use_only(&real_invs, &u_set, "realization invertible")?;

    Ok((u_vars, real_eqs, real_invs))
}

struct BuiltParamCands {
    b_vars: Vec<String>,
    base_value: Vec<ScalarLit>,
    reading_q: Vec<PolyExpr>,
    c_vars: Vec<String>,
    pi: Vec<PolyExpr>,
    cand_space: CandidateSpace,
    post_override_exprs: BTreeMap<String, PolyExpr>,
    extra_good_invs: Vec<NamedPoly>,
}

fn collect_all_branches_assigned(interp: &archsig_ir::IrInterpretation) -> BTreeSet<String> {
    if interp.branches.is_empty() {
        return BTreeSet::new();
    }
    let mut iter = interp.branches.iter().map(|br| {
        br.assigns
            .iter()
            .filter(|(_, _, bv, _, _)| !matches!(bv, CheckedBranchVal::Value(None)))
            .map(|(s, f, _, _, _)| format!("{s}.{f}"))
            .collect::<BTreeSet<String>>()
    });
    let first = iter.next().unwrap_or_default();
    iter.fold(first, |acc, set| acc.intersection(&set).cloned().collect())
}

fn poly_uses_any_param_var(expr: &PolyExpr, targets: &BTreeSet<String>) -> bool {
    if targets.is_empty() {
        return false;
    }
    let mut stack = vec![expr];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(node) = stack.pop() {
        if !seen.insert(node as *const PolyExpr as usize) {
            continue;
        }
        match node {
            PolyExpr::ParamVar(v) if targets.contains(v) => return true,
            PolyExpr::Neg(a) | PolyExpr::Pow(a, _) => stack.push(a),
            PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            _ => {}
        }
    }
    false
}

fn build_parametric_candidates(
    args: &SchemeFamilyArgs<'_>,
    branch_assigned_all: &BTreeSet<String>,
) -> Result<BuiltParamCands, InterpLowerStop> {
    let inp = args.inp;
    let b_coords = args.b_coords;
    let known_map = args.known_map;
    let missing_in_snap = args.missing_in_snap;
    let field_types = args.field_types;
    let zero = args.zero;
    let default_origin = args.default_origin;
    let ch = inp.change.ok_or_else(|| {
        stop_app("missing change specification for parametric candidate lowering")
    })?;
    if ch.when_expr.is_some()
        || ch.has_goal
        || !ch.fixed_decls.is_empty()
        || !ch.fixed_fields.is_empty()
    {
        return Err(stop_app(format!(
            "change `{}` uses `when`/`fix`/`goal` clauses unsupported in parametric interpretation scheme",
            ch.qname
        )));
    }

    let mut entity_params: Vec<(String, String)> = Vec::new();
    let mut scalar_params: Vec<(String, bool)> = Vec::new();
    for (pname, pty) in &ch.params {
        if let Some(tq) = resolve_entity_type_name(pty) {
            entity_params.push((pname.clone(), tq.to_owned()));
        } else if scalar_ty_matches_domain(pty, inp.domain).unwrap_or(false) {
            scalar_params.push((pname.clone(), matches!(pty, ResolvedType::Bool)));
        } else {
            return Err(stop_app(format!(
                "change `{}` parameter `{pname}` type `{pty:?}` is unsupported for domain `{}`",
                ch.qname, inp.domain
            )));
        }
    }
    if entity_params.len() != 1 || scalar_params.is_empty() {
        return Err(stop_app(format!(
            "parametric change `{}` requires exactly one entity parameter and >= 1 scalar parameters",
            ch.qname
        )));
    }
    let (ent_param, ent_tq) = &entity_params[0];

    let (b_vars, base_value, reading_q, mut c_vars, pi) =
        build_base_coords_and_pi(b_coords, zero, false);

    let mut cand_eqs = Vec::new();
    let mut var_polys = BTreeMap::new();
    for (sp, is_bool) in &scalar_params {
        let cs = format!("c_param:{sp}");
        if !c_vars.contains(&cs) {
            c_vars.push(cs.clone());
        }
        if *is_bool {
            cand_eqs.push(NamedPoly::new(
                format!("bool_cparam:{cs}"),
                bool_domain_poly(&cs, inp.domain)?,
            ));
        }
        var_polys.insert(sp.clone(), PolyExpr::ParamVar(cs));
    }

    let matching_subjects: Vec<&archsig_ir::IrSubject> = inp
        .snap
        .subjects
        .values()
        .map(std::sync::Arc::as_ref)
        .filter(|s| s.type_qname == *ent_tq || s.type_qname.ends_with(&format!(".{ent_tq}")))
        .collect();

    let mut cand_invs = Vec::new();
    let mut post_override_exprs: BTreeMap<String, PolyExpr> = BTreeMap::new();
    let mut extra_good_invs = Vec::new();
    let mut seen_allow: BTreeSet<(String, String)> = BTreeSet::new();
    let mut matched_allow = 0usize;

    for (cl_idx, cl) in ch.clauses.iter().enumerate() {
        match cl {
            IrChangeClause::Allow {
                target,
                field,
                value,
                ..
            } if target == ent_param => {
                for subj in &matching_subjects {
                    matched_allow += 1;
                    let coord = format!("{}.{field}", subj.id);
                    if !field_types.contains_key(&coord) {
                        return Err(stop_app(format!(
                            "change `{}` `allow {target}.{field}` targets non-scalar field",
                            ch.qname
                        )));
                    }
                    if !seen_allow.insert((subj.id.clone(), field.clone())) {
                        return Err(stop_app(format!(
                            "change `{}` declares multiple `allow` rules for `{coord}`",
                            ch.qname
                        )));
                    }
                    let field_vars = build_subject_field_vars(
                        subj,
                        ent_param,
                        known_map,
                        missing_in_snap,
                        branch_assigned_all,
                    );
                    let env = make_poly_env(
                        inp,
                        var_polys.clone(),
                        ent_param,
                        field_vars,
                        BTreeMap::new(),
                    );
                    let rhs = expr_to_poly(value, &env, 0)
                        .map_err(|e| poly_err_to_interp_stop(e, inp.snap_id))?;
                    check_poly_unobserved(std::slice::from_ref(&rhs), inp.snap_id)?;
                    if poly_uses_any_param_var(&rhs, branch_assigned_all) {
                        post_override_exprs.insert(coord, rhs);
                    } else {
                        let cname = format!("c:{coord}");
                        if !c_vars.contains(&cname) {
                            c_vars.push(cname.clone());
                        }
                        let eq = PolyExpr::diff(PolyExpr::ParamVar(cname), rhs);
                        cand_eqs.push(NamedPoly::new(
                            format!("allow:{}:{field}:{cl_idx}", subj.id),
                            eq,
                        ));
                    }
                }
            }
            IrChangeClause::Invertible(expr) => {
                for subj in &matching_subjects {
                    let field_vars = build_subject_field_vars(
                        subj,
                        ent_param,
                        known_map,
                        missing_in_snap,
                        branch_assigned_all,
                    );
                    let mut post_field_vars = BTreeMap::new();
                    for r in &ch.allows {
                        let (tq, fld) = &r.type_field;
                        if subj.type_qname == *tq || subj.type_qname.ends_with(&format!(".{tq}")) {
                            let ccoord = format!("{}.{fld}", subj.id);
                            let pexpr = post_override_exprs
                                .get(&ccoord)
                                .cloned()
                                .unwrap_or_else(|| PolyExpr::ParamVar(format!("c:{ccoord}")));
                            post_field_vars.insert((ent_param.clone(), fld.clone()), pexpr);
                        }
                    }
                    let env = make_poly_env(
                        inp,
                        var_polys.clone(),
                        ent_param,
                        field_vars,
                        post_field_vars,
                    );
                    let inv = expr_to_poly(expr, &env, 0)
                        .map_err(|e| poly_err_to_interp_stop(e, inp.snap_id))?;
                    check_poly_unobserved(std::slice::from_ref(&inv), inp.snap_id)?;
                    let named = NamedPoly::new(format!("cand_inv:{}:{cl_idx}", subj.id), inv);
                    if poly_uses_any_param_var(&named.expr, branch_assigned_all) {
                        extra_good_invs.push(named);
                    } else {
                        cand_invs.push(named);
                    }
                }
            }
            _ => {}
        }
    }

    let has_allow = ch
        .clauses
        .iter()
        .any(|c| matches!(c, IrChangeClause::Allow { .. }));
    if has_allow && matched_allow == 0 {
        return Err(stop_app(format!(
            "change `{}` allow clauses matched zero subjects in snapshot `{}`",
            ch.qname, inp.snap_id
        )));
    }

    let c_set: BTreeSet<String> = c_vars.iter().cloned().collect();
    verify_polys_use_only(&cand_eqs, &c_set, "candidate equation")?;
    verify_polys_use_only(&cand_invs, &c_set, "candidate invertible")?;

    Ok(BuiltParamCands {
        b_vars,
        base_value,
        reading_q,
        c_vars,
        pi,
        cand_space: CandidateSpace::PolynomialScheme {
            equations: cand_eqs,
            invertibles: cand_invs,
            origin: default_origin.clone(),
        },
        post_override_exprs,
        extra_good_invs,
    })
}

fn build_subject_field_vars(
    subj: &archsig_ir::IrSubject,
    param_name: &str,
    known_map: &BTreeMap<String, ScalarLit>,
    missing_in_snap: &BTreeMap<String, (String, String)>,
    branch_assigned_all: &BTreeSet<String>,
) -> BTreeMap<(String, String), PolyExpr> {
    let mut out = BTreeMap::new();
    for fname in subj.fields.keys() {
        let coord = format!("{}.{fname}", subj.id);
        let expr = if let Some(lit) = known_map.get(&coord) {
            PolyExpr::Const(lit.clone())
        } else if branch_assigned_all.contains(&coord) {
            PolyExpr::ParamVar(coord)
        } else if missing_in_snap.contains_key(&coord) {
            PolyExpr::unobserved(coord, None)
        } else {
            continue;
        };
        out.insert((param_name.to_owned(), fname.clone()), expr);
    }
    out
}

fn lower_target_goodness_scheme(
    inp: &BuildFamilyInput<'_>,
    branch_coords: &BTreeSet<String>,
    allowed_change_coords: &BTreeSet<String>,
    known_map: &BTreeMap<String, ScalarLit>,
    post_override_exprs: &BTreeMap<String, PolyExpr>,
    uc_set: &BTreeSet<String>,
) -> Result<(Vec<NamedPoly>, Vec<NamedPoly>), InterpLowerStop> {
    let mut good_eqs = Vec::new();
    let mut good_invs = Vec::new();

    for inv in inp.target_invs {
        if inv.when_expr.is_some() || !inv.scalar_params.is_empty() || inv.entity_params.len() != 1
        {
            return Err(stop_app(format!(
                "target invariant `{}` uses `when` or unsupported parameter arity in parametric scheme",
                inv.qname
            )));
        }
        let (pname, pty) = &inv.entity_params[0];
        let target_tq = resolve_entity_type_name(pty);
        let matching_subjects: Vec<_> = inp
            .snap
            .subjects
            .values()
            .filter(|s| {
                target_tq.is_some_and(|tq| {
                    s.type_qname == tq || s.type_qname.ends_with(&format!(".{tq}"))
                })
            })
            .collect();

        for subj in matching_subjects {
            let mut field_vars = BTreeMap::new();
            for fname in subj.fields.keys() {
                let coord = format!("{}.{fname}", subj.id);
                if let Some(ov_expr) = post_override_exprs.get(&coord) {
                    field_vars.insert((pname.clone(), fname.clone()), ov_expr.clone());
                } else if allowed_change_coords.contains(&coord) {
                    field_vars.insert(
                        (pname.clone(), fname.clone()),
                        PolyExpr::ParamVar(format!("c:{coord}")),
                    );
                } else if branch_coords.contains(&coord) {
                    field_vars.insert((pname.clone(), fname.clone()), PolyExpr::ParamVar(coord));
                } else if let Some(lit) = known_map.get(&coord) {
                    field_vars.insert((pname.clone(), fname.clone()), PolyExpr::Const(lit.clone()));
                } else if matches!(subj.fields.get(fname), Some(FieldState::Missing { .. })) {
                    field_vars.insert(
                        (pname.clone(), fname.clone()),
                        PolyExpr::unobserved(coord, None),
                    );
                }
            }
            let env = make_poly_env(inp, BTreeMap::new(), pname, field_vars, BTreeMap::new());
            let mut eqs = Vec::new();
            let mut invs = Vec::new();
            formula_to_poly_eqs_and_invs(&inv.body, &env, &mut eqs, &mut invs)
                .map_err(|e| poly_err_to_interp_stop(e, inp.snap_id))?;
            check_poly_unobserved(&eqs, inp.snap_id)?;
            check_poly_unobserved(&invs, inp.snap_id)?;
            for (idx, p) in eqs.into_iter().enumerate() {
                good_eqs.push(NamedPoly::new(
                    format!("{}:{}:{idx}", inv.qname, subj.id),
                    p,
                ));
            }
            for (idx, p) in invs.into_iter().enumerate() {
                good_invs.push(NamedPoly::new(
                    format!("{}:{}:inv:{idx}", inv.qname, subj.id),
                    p,
                ));
            }
        }
    }

    verify_polys_use_only(&good_eqs, uc_set, "goodness equation")?;
    verify_polys_use_only(&good_invs, uc_set, "goodness invertible")?;
    Ok((good_eqs, good_invs))
}

fn scalar_ty_matches_domain(ty: &ResolvedType, domain: &CoeffDomain) -> Option<bool> {
    match ty {
        ResolvedType::Z => Some(matches!(domain, CoeffDomain::Z)),
        ResolvedType::Q => Some(matches!(domain, CoeffDomain::Q)),
        ResolvedType::Fp(p) => Some(matches!(domain, CoeffDomain::Fp(q) if q == p)),
        ResolvedType::Bool => Some(true),
        _ => None,
    }
}

fn try_scalar_int(v: i64, domain: &CoeffDomain) -> Result<ScalarLit, InterpLowerStop> {
    int_to_scalar(&BigInt::from(v), domain).map_err(|e| InterpLowerStop::Undetermined {
        code: UndeterminedCode::UnsupportedCoeffRing,
        limit_info: None,
        missing_slots: BTreeSet::new(),
        detail: e.message(),
    })
}

fn branch_val_to_poly(
    bv: &CheckedBranchVal,
    domain: &CoeffDomain,
    pmap: &BTreeMap<String, String>,
    env: &PolyLowerEnv<'_>,
    snap_id: &str,
) -> Result<PolyExpr, InterpLowerStop> {
    match bv {
        CheckedBranchVal::Value(Some(v)) => ir_value_to_poly(v, domain, pmap).ok_or_else(|| {
            stop_app("branch assignment value incompatible with parametric polynomial scheme")
        }),
        CheckedBranchVal::Value(None) => Err(stop_app(
            "branch assignment value incompatible with parametric polynomial scheme",
        )),
        CheckedBranchVal::Expr(e) => {
            let p = expr_to_poly(e, env, 0).map_err(|err| poly_err_to_interp_stop(err, snap_id))?;
            check_poly_unobserved(std::slice::from_ref(&p), snap_id)?;
            Ok(p)
        }
    }
}

fn bool_domain_poly(var: &str, domain: &CoeffDomain) -> Result<PolyExpr, InterpLowerStop> {
    Ok(PolyExpr::prod(
        PolyExpr::ParamVar(var.to_owned()),
        PolyExpr::diff(
            PolyExpr::ParamVar(var.to_owned()),
            PolyExpr::Const(try_scalar_int(1, domain)?),
        ),
    ))
}

fn make_poly_env<'a>(
    inp: &'a BuildFamilyInput<'a>,
    var_polys: BTreeMap<String, PolyExpr>,
    entity_param: &str,
    field_vars: BTreeMap<(String, String), PolyExpr>,
    post_field_vars: BTreeMap<(String, String), PolyExpr>,
) -> PolyLowerEnv<'a> {
    PolyLowerEnv {
        ir: inp.ir,
        snapshot_id: Some(inp.snap_id),
        domain: inp.domain.clone(),
        var_polys,
        entity_params: BTreeSet::from([entity_param.to_owned()]),
        field_vars,
        post_field_vars,
        arg_vars: BTreeMap::new(),
    }
}

fn stop_app(detail: impl Into<String>) -> InterpLowerStop {
    InterpLowerStop::Undetermined {
        code: UndeterminedCode::ApplicabilityConditionNotMet,
        limit_info: None,
        missing_slots: BTreeSet::new(),
        detail: detail.into(),
    }
}

fn ir_value_to_poly(
    v: &IrValue,
    domain: &CoeffDomain,
    pmap: &BTreeMap<String, String>,
) -> Option<PolyExpr> {
    match v {
        IrValue::Ident(name) => pmap.get(name).map(|sym| PolyExpr::ParamVar(sym.clone())),
        _ => ir_value_to_scalar(v, domain).map(PolyExpr::Const),
    }
}

fn formula_to_poly_eqs_and_invs(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    eqs: &mut Vec<PolyExpr>,
    invs: &mut Vec<PolyExpr>,
) -> Result<(), PolyLowerError> {
    match &expr.kind {
        TypedExprKind::Bool(true) => Ok(()),
        TypedExprKind::Bool(false) => {
            eqs.push(PolyExpr::Const(int_to_scalar(
                &BigInt::from(1),
                &env.domain,
            )?));
            Ok(())
        }
        TypedExprKind::Binary {
            op: BinaryOp::And,
            lhs,
            rhs,
        } => {
            formula_to_poly_eqs_and_invs(lhs, env, eqs, invs)?;
            formula_to_poly_eqs_and_invs(rhs, env, eqs, invs)
        }
        TypedExprKind::Binary {
            op: op @ (BinaryOp::Eq | BinaryOp::NotEq),
            lhs,
            rhs,
        } => push_diff(*op == BinaryOp::Eq, lhs, rhs, env, eqs, invs),
        TypedExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => match &inner.kind {
            TypedExprKind::Binary {
                op: op @ (BinaryOp::Eq | BinaryOp::NotEq),
                lhs,
                rhs,
            } => push_diff(*op == BinaryOp::NotEq, lhs, rhs, env, eqs, invs),
            TypedExprKind::Bool(true) => {
                eqs.push(PolyExpr::Const(int_to_scalar(
                    &BigInt::from(1),
                    &env.domain,
                )?));
                Ok(())
            }
            TypedExprKind::Bool(false) => Ok(()),
            _ => Err(PolyLowerError::NonPolynomial(
                "unsupported negation inside parametric polynomial constraint".to_owned(),
            )),
        },
        _ => Err(PolyLowerError::NonPolynomial(
            "non-polynomial guard or inequality cannot be lowered to polynomial scheme".to_owned(),
        )),
    }
}

fn push_diff(
    is_eq: bool,
    lhs: &TypedExpr,
    rhs: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    eqs: &mut Vec<PolyExpr>,
    invs: &mut Vec<PolyExpr>,
) -> Result<(), PolyLowerError> {
    let diff = PolyExpr::diff(
        expr_or_bool_to_poly(lhs, env)?,
        expr_or_bool_to_poly(rhs, env)?,
    );
    if is_eq {
        eqs.push(diff);
    } else {
        invs.push(diff);
    }
    Ok(())
}

fn expr_or_bool_to_poly(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
) -> Result<PolyExpr, PolyLowerError> {
    match &expr.kind {
        TypedExprKind::Bool(b) => Ok(PolyExpr::Const(int_to_scalar(
            &BigInt::from(i64::from(*b)),
            &env.domain,
        )?)),
        _ => expr_to_poly(expr, env, 0),
    }
}

fn check_poly_unobserved(polys: &[PolyExpr], snap_id: &str) -> Result<(), InterpLowerStop> {
    let mut raw = BTreeSet::new();
    for p in polys {
        p.collect_unobserved(&mut raw);
    }
    if raw.is_empty() {
        return Ok(());
    }
    Err(stop_unobs(snap_id, raw))
}

fn stop_unobs(snap_id: &str, raw: BTreeSet<String>) -> InterpLowerStop {
    let missing_slots = crate::shigure_bridge::raw_slots_to_keys(Some(snap_id), &raw);
    InterpLowerStop::Undetermined {
        code: UndeterminedCode::UnobservedDependency,
        limit_info: None,
        missing_slots,
        detail: format!(
            "parametric scheme depends on unobserved slot(s): {}",
            raw.into_iter().collect::<Vec<_>>().join(", ")
        ),
    }
}

fn verify_polys_use_only(
    polys: &[NamedPoly],
    allowed: &BTreeSet<String>,
    context: &str,
) -> Result<(), InterpLowerStop> {
    for np in polys {
        let mut states = BTreeSet::new();
        let mut args = BTreeSet::new();
        let mut params = BTreeSet::new();
        np.expr.collect_vars(&mut states, &mut args, &mut params);
        if !states.is_empty() || !args.is_empty() {
            return Err(stop_app(format!(
                "{context} `{}` contains unexpected state/arg variables",
                np.name
            )));
        }
        for p in params {
            if !allowed.contains(&p) {
                return Err(stop_app(format!(
                    "{context} `{}` references unknown variable `{p}`",
                    np.name
                )));
            }
        }
    }
    Ok(())
}

fn poly_err_to_interp_stop(err: PolyLowerError, snap_id: &str) -> InterpLowerStop {
    match err {
        PolyLowerError::Cancelled { signal, detail } => {
            InterpLowerStop::Interrupted(EvalError::interrupted(signal, detail))
        }
        PolyLowerError::UnsupportedCoeffDomain(detail) => InterpLowerStop::Undetermined {
            code: UndeterminedCode::UnsupportedCoeffRing,
            limit_info: None,
            missing_slots: BTreeSet::new(),
            detail,
        },
        PolyLowerError::ResourceLimitExceeded { info, detail } => InterpLowerStop::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            missing_slots: BTreeSet::new(),
            limit_info: Some(info),
            detail,
        },
        PolyLowerError::Unobserved(raw) => stop_unobs(snap_id, raw),
        other => stop_app(other.message()),
    }
}
