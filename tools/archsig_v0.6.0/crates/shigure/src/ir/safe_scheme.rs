//! AAT 第24章（§24.1–24.6）全域多項式操作の最大安全状態スキーム IR と検証済み構築。

use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::ir::validate::ValidationError;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafeSchemeLawSpec {
    pub name: String,
    pub poly: PolyExpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafeSchemeOpSpec {
    pub name: String,
    pub guard: Option<String>,
    pub updates: BTreeMap<String, PolyExpr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafeSchemeInitialStateSpec {
    pub id: String,
    pub values: BTreeMap<String, ScalarLit>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafeSchemeDualStateSpec {
    pub id: String,
    pub values: BTreeMap<String, (ScalarLit, ScalarLit)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafeSchemeTaskSpec {
    pub name: String,
    pub coeff_domain: CoeffDomain,
    pub provenance: Provenance,
    pub vars: Vec<String>,
    pub laws: Vec<SafeSchemeLawSpec>,
    pub operations: Vec<SafeSchemeOpSpec>,
    pub initial_states: Vec<SafeSchemeInitialStateSpec>,
    pub dual_states: Vec<SafeSchemeDualStateSpec>,
    pub unobserved_slots: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedSafeSchemeTask {
    spec: SafeSchemeTaskSpec,
}

impl CheckedSafeSchemeTask {
    pub fn spec(&self) -> &SafeSchemeTaskSpec {
        &self.spec
    }

    pub fn coeff_domain(&self) -> &CoeffDomain {
        &self.spec.coeff_domain
    }

    pub fn provenance(&self) -> &Provenance {
        &self.spec.provenance
    }
}

fn err(msg: impl Into<String>) -> ValidationError {
    ValidationError::ConversionError { detail: msg.into() }
}

pub fn validate_safe_scheme_task(
    spec: SafeSchemeTaskSpec,
) -> Result<CheckedSafeSchemeTask, ValidationError> {
    if spec.name.trim().is_empty() {
        return Err(err("task name cannot be empty"));
    }
    if spec.vars.is_empty() {
        return Err(err(format!(
            "task `{}` requires non-empty `vars`",
            spec.name
        )));
    }
    let mut var_set = BTreeSet::new();
    for v in &spec.vars {
        if v.trim().is_empty() || !var_set.insert(v.as_str()) {
            return Err(err(format!("invalid or duplicate state variable `{v}`")));
        }
    }
    let mut law_names = BTreeSet::new();
    for l in &spec.laws {
        if l.name.trim().is_empty() || !law_names.insert(l.name.as_str()) {
            return Err(err(format!("invalid or duplicate law `{}`", l.name)));
        }
    }
    let mut op_names = BTreeSet::new();
    for op in &spec.operations {
        if op.name.trim().is_empty() || !op_names.insert(op.name.as_str()) {
            return Err(err(format!("invalid or duplicate operation `{}`", op.name)));
        }
        for k in op.updates.keys() {
            if !var_set.contains(k.as_str()) {
                return Err(err(format!(
                    "operation `{}` updates unknown variable `{k}`",
                    op.name
                )));
            }
        }
        if op.guard.is_none() {
            for v in &spec.vars {
                if !op.updates.contains_key(v) {
                    return Err(err(format!(
                        "operation `{}` missing update for state variable `{v}`",
                        op.name
                    )));
                }
            }
        }
    }
    let mut init_ids = BTreeSet::new();
    for st in &spec.initial_states {
        if st.id.trim().is_empty() || !init_ids.insert(st.id.as_str()) {
            return Err(err(format!(
                "invalid or duplicate initial_state `{}`",
                st.id
            )));
        }
        if st.values.len() != spec.vars.len()
            || !spec.vars.iter().all(|v| st.values.contains_key(v))
        {
            return Err(err(format!(
                "initial_state `{}` assignments must match `vars`",
                st.id
            )));
        }
    }
    let mut dual_ids = BTreeSet::new();
    for st in &spec.dual_states {
        if st.id.trim().is_empty() || !dual_ids.insert(st.id.as_str()) {
            return Err(err(format!("invalid or duplicate dual_state `{}`", st.id)));
        }
        if st.values.len() != spec.vars.len()
            || !spec.vars.iter().all(|v| st.values.contains_key(v))
        {
            return Err(err(format!(
                "dual_state `{}` assignments must match `vars`",
                st.id
            )));
        }
    }
    Ok(CheckedSafeSchemeTask { spec })
}
