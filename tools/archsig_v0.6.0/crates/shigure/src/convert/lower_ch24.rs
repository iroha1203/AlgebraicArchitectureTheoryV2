//! `CheckedInputs` から `CheckedSafeSchemeTask` への lowering（AAT 第24章 #6838）。

use super::lower::lower_coeff_domain;
use super::lower_expr::{lower_poly_expr, lower_scalar_lit};
use super::lower_morphism::{ensure_snapshot_exists, select_named_decl};
use super::lower_phase4_lift_artin::lower_p4_origins;
use crate::ir::morphism::substitute_poly_expr_iter;
use crate::ir::presentation::CoordValue;
use crate::ir::provenance::Provenance;
use crate::ir::safe_scheme::{
    CheckedSafeSchemeTask, SafeSchemeDualStateSpec, SafeSchemeInitialStateSpec, SafeSchemeLawSpec,
    SafeSchemeOpSpec, SafeSchemeTaskSpec, validate_safe_scheme_task,
};
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::ir::validate::ValidationError;
use archsig_input::input::CheckedInputs;
use archsig_input::law::shigure::ast_ch24::ShigureSafeSchemeTask;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn convert_safe_scheme_task(
    inputs: &CheckedInputs,
    task_name: Option<&str>,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
) -> Result<CheckedSafeSchemeTask, ValidationError> {
    let shig = inputs.law().shigure();
    let (_, decl): (&str, &ShigureSafeSchemeTask) =
        select_named_decl(&shig.safe_scheme_tasks, task_name, "shigure safe_scheme")?;

    let coeff_domain = lower_coeff_domain(&decl.coeff_domain);
    let context = format!("shigure_safe_scheme `{}`", decl.name);
    ensure_snapshot_exists(inputs.archmap(), snapshot_id, &context)?;
    let (mut origin_refs, fallback_ref) =
        lower_p4_origins(&decl.origins, inputs.archmap(), &decl.name, &context)?;

    let mut unobserved_slots = Vec::new();
    let mut coord_subs: BTreeMap<String, PolyExpr> = BTreeMap::new();
    let mut param_vars = BTreeSet::new();
    for coord in &decl.observed_coords {
        param_vars.insert(coord.id.clone());
        let (val, label) = super::lower_observed::resolve_member_coord_val(
            &coord.value,
            inputs.archmap(),
            snapshot_id,
            bindings,
            Some(&coord.id),
            &coeff_domain,
            &fallback_ref,
            &format!("{context}.coord `{}`", coord.id),
            &mut origin_refs,
        )?;
        match val {
            CoordValue::Observed(lit) => {
                coord_subs.insert(coord.id.clone(), PolyExpr::Const(lit));
            }
            CoordValue::Missing | CoordValue::Symbolic => {
                unobserved_slots.push(label);
            }
        }
    }

    let state_vars: BTreeSet<String> = decl.vars.iter().cloned().collect();
    let empty_vars = BTreeSet::new();
    let empty_subs = BTreeMap::new();
    let zero_dummy = match &coeff_domain {
        CoeffDomain::Z => ScalarLit::Z(num_bigint::BigInt::from(0)),
        CoeffDomain::Q => ScalarLit::Q {
            num: num_bigint::BigInt::from(0),
            den: num_bigint::BigInt::from(1),
        },
        CoeffDomain::Fp(p) => ScalarLit::Fp {
            value: num_bigint::BigUint::from(0u32),
            modulus: p.clone(),
        },
    };

    let mut laws = Vec::with_capacity(decl.laws.len());
    for l in &decl.laws {
        let poly_raw = lower_poly_expr(
            &l.poly,
            &coeff_domain,
            &state_vars,
            &empty_vars,
            &param_vars,
            None,
            &format!("{context}.law `{}`", l.name),
        )?;
        let poly = substitute_poly_expr_iter(&poly_raw, &coord_subs, &empty_subs, &coord_subs);
        laws.push(SafeSchemeLawSpec {
            name: l.name.clone(),
            poly,
        });
    }

    let mut operations = Vec::with_capacity(decl.operations.len());
    for op in &decl.operations {
        let mut updates = BTreeMap::new();
        for (v, expr) in &op.updates {
            let expr_raw = lower_poly_expr(
                expr,
                &coeff_domain,
                &state_vars,
                &empty_vars,
                &param_vars,
                None,
                &format!("{context}.operation `{}`.{v}", op.name),
            )?;
            updates.insert(
                v.clone(),
                substitute_poly_expr_iter(&expr_raw, &coord_subs, &empty_subs, &coord_subs),
            );
        }
        operations.push(SafeSchemeOpSpec {
            name: op.name.clone(),
            guard: op.guard.clone(),
            updates,
        });
    }

    let mut initial_states = Vec::with_capacity(decl.initial_states.len());
    for st in &decl.initial_states {
        let mut values = BTreeMap::new();
        for (v, val) in &st.values {
            let (resolved, label) = super::lower_observed::resolve_member_coord_val(
                val,
                inputs.archmap(),
                snapshot_id,
                bindings,
                Some(v),
                &coeff_domain,
                &fallback_ref,
                &format!("{context}.initial_state `{}`.{v}", st.id),
                &mut origin_refs,
            )?;
            match resolved {
                CoordValue::Observed(lit) => {
                    values.insert(v.clone(), lit);
                }
                CoordValue::Missing | CoordValue::Symbolic => {
                    unobserved_slots.push(label);
                    values.insert(v.clone(), zero_dummy.clone());
                }
            }
        }
        initial_states.push(SafeSchemeInitialStateSpec {
            id: st.id.clone(),
            values,
        });
    }

    let mut dual_states = Vec::with_capacity(decl.dual_states.len());
    for st in &decl.dual_states {
        let mut values = BTreeMap::new();
        for (v, (c_lit, e_lit)) in &st.values {
            let c = lower_scalar_lit(
                c_lit,
                &coeff_domain,
                &format!("{context}.dual_state `{}`", st.id),
            )?;
            let e = lower_scalar_lit(
                e_lit,
                &coeff_domain,
                &format!("{context}.dual_state `{}`", st.id),
            )?;
            values.insert(v.clone(), (c, e));
        }
        dual_states.push(SafeSchemeDualStateSpec {
            id: st.id.clone(),
            values,
        });
    }

    validate_safe_scheme_task(SafeSchemeTaskSpec {
        name: decl.name.clone(),
        coeff_domain,
        provenance: Provenance::new(origin_refs.into_iter().collect(), vec![]),
        vars: decl.vars.clone(),
        laws,
        operations,
        initial_states,
        dual_states,
        unobserved_slots,
    })
}
