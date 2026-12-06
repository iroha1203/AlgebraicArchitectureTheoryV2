//! `shigure safe_scheme` 宣言（AAT 第24章 §24.1–24.6）の静的意味検査。

use super::ast_ch24::*;
use super::ast_ext::ShigureScalarLit;
use super::ast_phase3::RawMemberCoordValue;
use super::check::{
    CResult, CoordCheckCtx, LiteralDomainRule, check_coeff_domain, check_member_coord_value,
    check_poly_literals, check_poly_vars,
};
use super::check_phase4_lift_artin::{check_p4_origins, p4_type_err};
use super::*;
use crate::law::ast::Span;
use crate::law::check::{Checker, duplicate, reference};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::InputError;
use std::collections::{BTreeMap, HashSet};

pub(super) fn check_all_ch24_tasks<E: InputError>(
    checker: &Checker<'_, E>,
    out: &mut CheckedShigureDecls,
    control: &Control,
) -> CResult<(), E> {
    let readings = checker.ast.clone();
    for (r_idx, r) in readings.iter().enumerate() {
        for d in &r.shigure_decls {
            if let ShigureDeclAst::SafeScheme(raw) = d {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                let checked =
                    check_safe_scheme(raw.as_ref(), r_idx, &r.name.name, checker, control)?;
                out.safe_scheme_tasks.insert(checked.name.clone(), checked);
            }
        }
    }
    Ok(())
}

fn check_safe_scheme<E: InputError>(
    raw: &RawSafeSchemeTask,
    r_idx: usize,
    reading_name: &str,
    checker: &Checker<'_, E>,
    control: &Control,
) -> CResult<ShigureSafeSchemeTask, E> {
    let full_name = crate::law::check::full(reading_name, &[&raw.name.name]);
    let context = format!("`shigure safe_scheme` `{}`", raw.name.name);
    let coeff_domain = match &raw.domain {
        Some(dom) => check_coeff_domain(dom, control)?,
        None => ShigureCoeffDomain::Q,
    };
    let origins = check_p4_origins(&raw.origins, raw.span, &context)?;

    let (raw_vars, vars_span) = raw
        .vars
        .as_ref()
        .ok_or_else(|| {
            // パーサが検査済みだが防御的に維持する。
            archsig_common::issue::Issue::law(
                archsig_common::issue::Code::Syntax,
                raw.span,
                "`shigure safe_scheme` requires a `vars` clause",
            )
        })
        .map_err(|e| E::from(Box::new(e)))?;

    if raw_vars.is_empty() {
        return p4_type_err(*vars_span, format!("{context} requires non-empty `vars`"));
    }
    let mut var_set: HashSet<&str> = HashSet::new();
    let mut vars = Vec::with_capacity(raw_vars.len());
    for v in raw_vars {
        if !var_set.insert(v.name.as_str()) {
            return duplicate(v.span, format!("duplicate state variable `{}`", v.name));
        }
        vars.push(v.name.clone());
    }

    let coord_ctx = CoordCheckCtx {
        coeff_domain: &coeff_domain,
        r_idx,
        checker,
        control,
    };
    let mut seen_coords = HashSet::new();
    let mut observed_coords = Vec::with_capacity(raw.observed_coords.len());
    for c in &raw.observed_coords {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if var_set.contains(c.id.name.as_str()) {
            return duplicate(
                c.id.span,
                format!(
                    "coord `{}` conflicts with state variable in {context}",
                    c.id.name
                ),
            );
        }
        if !seen_coords.insert(c.id.name.as_str()) {
            return duplicate(
                c.id.span,
                format!("duplicate coord `{}` in {context}", c.id.name),
            );
        }
        let val = check_member_coord_value(&c.value, &coord_ctx, c.span)?;
        observed_coords.push(ShigureSafeSchemeCoordSpec {
            id: c.id.name.clone(),
            value: val,
            span: c.span,
        });
    }

    let mut poly_allowed: HashSet<&str> = var_set.clone();
    for c in &observed_coords {
        poly_allowed.insert(c.id.as_str());
    }

    let laws = check_laws(&raw.laws, &coeff_domain, &poly_allowed, control)?;
    let operations = check_operations(
        &raw.operations,
        &vars,
        &var_set,
        &poly_allowed,
        &coeff_domain,
        control,
    )?;
    let initial_states =
        check_initial_states(&raw.initial_states, &vars, &var_set, &coord_ctx, control)?;
    let dual_states = check_dual_states(&raw.dual_states, &vars, &var_set, &coord_ctx, control)?;

    Ok(ShigureSafeSchemeTask {
        name: full_name,
        reading: reading_name.to_owned(),
        coeff_domain,
        origins,
        observed_coords,
        vars,
        laws,
        operations,
        initial_states,
        dual_states,
        span: raw.span,
    })
}

fn check_laws<E: InputError>(
    raw_laws: &[RawSafeSchemeLawDecl],
    coeff_domain: &ShigureCoeffDomain,
    allowed: &HashSet<&str>,
    control: &Control,
) -> CResult<Vec<ShigureSafeSchemeLawDecl>, E> {
    let mut seen = HashSet::new();
    let mut out = Vec::with_capacity(raw_laws.len());
    for l in raw_laws {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !seen.insert(l.name.name.as_str()) {
            return duplicate(l.name.span, format!("duplicate law `{}`", l.name.name));
        }
        check_poly_vars(
            &l.poly,
            allowed,
            l.span,
            "`shigure safe_scheme` law",
            control,
        )?;
        check_poly_literals(
            &l.poly,
            LiteralDomainRule::Exact(coeff_domain),
            l.span,
            control,
        )?;
        out.push(ShigureSafeSchemeLawDecl {
            name: l.name.name.clone(),
            poly: l.poly.clone(),
            span: l.span,
        });
    }
    Ok(out)
}

fn check_operations<E: InputError>(
    raw_ops: &[RawSafeSchemeOpDecl],
    vars: &[String],
    var_set: &HashSet<&str>,
    poly_allowed: &HashSet<&str>,
    coeff_domain: &ShigureCoeffDomain,
    control: &Control,
) -> CResult<Vec<ShigureSafeSchemeOpDecl>, E> {
    let mut seen_ops = HashSet::new();
    let mut out = Vec::with_capacity(raw_ops.len());
    for op in raw_ops {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !seen_ops.insert(op.name.name.as_str()) {
            return duplicate(
                op.name.span,
                format!("duplicate operation `{}`", op.name.name),
            );
        }
        let op_ctx = format!("`shigure safe_scheme` operation `{}`", op.name.name);
        if let Some((guard_str, g_span)) = &op.guard {
            if guard_str.trim().is_empty() {
                return p4_type_err(*g_span, format!("{op_ctx} guard cannot be empty"));
            }
            let mut updates = BTreeMap::new();
            for (v, expr, uspan) in &op.updates {
                if !var_set.contains(v.name.as_str()) {
                    return reference(
                        v.span,
                        format!("unknown state variable `{}` in {op_ctx}", v.name),
                    );
                }
                if updates.contains_key(&v.name) {
                    return duplicate(
                        v.span,
                        format!("duplicate assignment to `{}` in {op_ctx}", v.name),
                    );
                }
                check_poly_vars(expr, poly_allowed, *uspan, &op_ctx, control)?;
                check_poly_literals(
                    expr,
                    LiteralDomainRule::Exact(coeff_domain),
                    *uspan,
                    control,
                )?;
                updates.insert(v.name.clone(), expr.clone());
            }
            out.push(ShigureSafeSchemeOpDecl {
                name: op.name.name.clone(),
                guard: Some(guard_str.clone()),
                updates,
                span: op.span,
            });
            continue;
        }
        let mut updates = BTreeMap::new();
        for (v, expr, uspan) in &op.updates {
            if !var_set.contains(v.name.as_str()) {
                return reference(
                    v.span,
                    format!("unknown state variable `{}` in {op_ctx}", v.name),
                );
            }
            if updates.contains_key(&v.name) {
                return duplicate(
                    v.span,
                    format!("duplicate assignment to `{}` in {op_ctx}", v.name),
                );
            }
            check_poly_vars(expr, poly_allowed, *uspan, &op_ctx, control)?;
            check_poly_literals(
                expr,
                LiteralDomainRule::Exact(coeff_domain),
                *uspan,
                control,
            )?;
            updates.insert(v.name.clone(), expr.clone());
        }
        for v in vars {
            if !updates.contains_key(v) {
                return p4_type_err(
                    op.span,
                    format!("{op_ctx} missing update for state variable `{v}`"),
                );
            }
        }
        out.push(ShigureSafeSchemeOpDecl {
            name: op.name.name.clone(),
            guard: None,
            updates,
            span: op.span,
        });
    }
    Ok(out)
}

fn check_initial_states<E: InputError>(
    raw_states: &[RawSafeSchemeInitialState],
    vars: &[String],
    var_set: &HashSet<&str>,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    control: &Control,
) -> CResult<Vec<ShigureSafeSchemeInitialState>, E> {
    let mut seen_ids = HashSet::new();
    let mut out = Vec::with_capacity(raw_states.len());
    for st in raw_states {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !seen_ids.insert(st.id.name.as_str()) {
            return duplicate(
                st.id.span,
                format!("duplicate initial_state `{}`", st.id.name),
            );
        }
        let st_ctx = format!("`shigure safe_scheme` initial_state `{}`", st.id.name);
        let mut values = BTreeMap::new();
        for (v, val, vspan) in &st.values {
            if !var_set.contains(v.name.as_str()) {
                return reference(
                    v.span,
                    format!("unknown state variable `{}` in {st_ctx}", v.name),
                );
            }
            if values.contains_key(&v.name) {
                return duplicate(
                    v.span,
                    format!("duplicate assignment to `{}` in {st_ctx}", v.name),
                );
            }
            let checked = check_member_coord_value(val, coord_ctx, *vspan)?;
            values.insert(v.name.clone(), checked);
        }
        for v in vars {
            if !values.contains_key(v) {
                return p4_type_err(
                    st.span,
                    format!("{st_ctx} missing assignment for state variable `{v}`"),
                );
            }
        }
        out.push(ShigureSafeSchemeInitialState {
            id: st.id.name.clone(),
            values,
            span: st.span,
        });
    }
    Ok(out)
}

fn check_dual_states<E: InputError>(
    raw_states: &[RawSafeSchemeDualState],
    vars: &[String],
    var_set: &HashSet<&str>,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    control: &Control,
) -> CResult<Vec<ShigureSafeSchemeDualState>, E> {
    let mut seen_ids = HashSet::new();
    let mut out = Vec::with_capacity(raw_states.len());
    for st in raw_states {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !seen_ids.insert(st.id.name.as_str()) {
            return duplicate(st.id.span, format!("duplicate dual_state `{}`", st.id.name));
        }
        let st_ctx = format!("`shigure safe_scheme` dual_state `{}`", st.id.name);
        let mut values = BTreeMap::new();
        for (v, c_lit, e_lit, vspan) in &st.values {
            if !var_set.contains(v.name.as_str()) {
                return reference(
                    v.span,
                    format!("unknown state variable `{}` in {st_ctx}", v.name),
                );
            }
            if values.contains_key(&v.name) {
                return duplicate(
                    v.span,
                    format!("duplicate assignment to `{}` in {st_ctx}", v.name),
                );
            }
            let c_chk = check_scalar_domain(c_lit, coord_ctx, *vspan)?;
            let e_chk = check_scalar_domain(e_lit, coord_ctx, *vspan)?;
            values.insert(v.name.clone(), (c_chk, e_chk));
        }
        for v in vars {
            if !values.contains_key(v) {
                return p4_type_err(
                    st.span,
                    format!("{st_ctx} missing assignment for state variable `{v}`"),
                );
            }
        }
        out.push(ShigureSafeSchemeDualState {
            id: st.id.name.clone(),
            values,
            span: st.span,
        });
    }
    Ok(out)
}

fn check_scalar_domain<E: InputError>(
    lit: &ShigureScalarLit,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    span: Span,
) -> CResult<ShigureScalarLit, E> {
    let raw = RawMemberCoordValue::Literal(lit.clone());
    match check_member_coord_value(&raw, coord_ctx, span)? {
        ShigureMemberCoordValue::Literal(s) => Ok(s),
        _ => {
            unreachable!("RawMemberCoordValue::Literal checks to ShigureMemberCoordValue::Literal")
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::definition::check_definitions;
    use crate::law::check_law;

    fn sample_defs() -> (crate::definition::CheckedDefinitions, String) {
        let json = r#"{
          "format": "archsig.atom-definition/1",
          "semantics": "archsig/0.6.0",
          "vocabularies": [{
            "semantics": "archsig/0.6.0",
            "namespace": "Ch24Test",
            "version": "1",
            "dependencies": [],
            "declarations": [{
              "kind": "entity",
              "name": "Ch24Test.Mod",
              "meaning": "Ch24 input test.",
              "parameters": [],
              "fields": [{ "name": "port", "type": "Q", "meaning": "Port." }],
              "alignments": []
            }]
          }]
        }"#;
        let defs = check_definitions(&[("def", json.as_bytes())]).unwrap();
        let digest = defs.vocabularies()["Ch24Test"].digest.clone();
        (defs, digest)
    }

    fn wrap(digest: &str, body: &str) -> String {
        format!(
            "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch24R {{\n  use vocabulary Ch24Test version \"1\" digest \"{digest}\";\n{body}\n}}\n"
        )
    }

    #[test]
    fn ch24_parses_and_checks_valid_declarations() {
        let (defs, digest) = sample_defs();
        let law = wrap(
            &digest,
            r#"
  shigure safe_scheme Ex245 {
    domain Q;
    origin static_analysis "src/mod.rs";
    coord a observed Ch24Test.Mod.port;
    vars [x];
    law l1: 3 * x + 1 = 0;
    operation f { x = a * x + rat(1, 2); }
    initial_state s0 { x = observed Ch24Test.Mod.port; }
    dual_state d0 { x = [0, 1]; }
  }

  shigure safe_scheme Prop247 {
    domain Z;
    origin static_analysis "src/mod.rs";
    vars [x, y];
    law l1: y;
    operation step {
      guard "x > 0";
      x = x - 1;
      y = y;
    }
  }
"#,
        );
        let checked = check_law(law.as_bytes(), &defs).expect("valid ch24 safe_scheme");
        let t = &checked.shigure().safe_scheme_tasks["Ch24R.Ex245"];
        assert_eq!(t.vars, vec!["x"]);
        assert_eq!(t.operations.len(), 1);
        assert_eq!(t.dual_states.len(), 1);
        let g = &checked.shigure().safe_scheme_tasks["Ch24R.Prop247"];
        assert_eq!(g.operations[0].guard.as_deref(), Some("x > 0"));
    }

    #[test]
    fn ch24_rejects_invalid_vars_domains_and_conclusions() {
        let (defs, digest) = sample_defs();
        for bad in [
            r#"shigure safe_scheme Bad {
                domain Z;
                origin static_analysis "src/mod.rs";
                vars [x];
                law l1: rat(1, 2) * x;
            }"#,
            r#"shigure safe_scheme Bad2 {
                domain Q;
                origin static_analysis "src/mod.rs";
                vars [x, y];
                operation f { x = x + 1; }
            }"#,
            r#"shigure safe_scheme Bad3 {
                domain Q;
                origin static_analysis "src/mod.rs";
                vars [x];
                law l1: z;
            }"#,
            r#"shigure safe_scheme Bad4 {
                domain Q;
                origin static_analysis "src/mod.rs";
                vars [x];
                stabilizing_word_length;
            }"#,
            r#"shigure safe_scheme Bad5 {
                domain Q;
                origin static_analysis "src/mod.rs";
                vars [x, x];
            }"#,
            r#"shigure safe_scheme Bad6 {
                domain Q;
                origin static_analysis "src/mod.rs";
                vars [x];
                operation f { x = x; x = x + 1; }
            }"#,
            r#"shigure safe_scheme Bad7 {
                domain Q;
                origin static_analysis "src/mod.rs";
                vars [pulled_back_poly];
            }"#,
            r#"shigure safe_scheme Bad8 {
                domain Q;
                origin static_analysis "src/mod.rs";
                vars [x];
                law non_reduced_preserved: x = 0;
            }"#,
            r#"shigure safe_scheme Bad9 {
                domain Q;
                origin static_analysis "src/mod.rs";
                vars [x];
                initial_state_results;
            }"#,
            r#"shigure safe_scheme Bad10 {
                domain Q;
                origin static_analysis "src/mod.rs";
                vars [x];
                dual_state_results;
            }"#,
            r#"shigure safe_scheme Bad11 {
                domain Q;
                origin static_analysis "src/mod.rs";
                vars [x];
                operation f { guard "   "; x = x; }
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
