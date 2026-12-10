//! AAT 第23章 §23.4（有限ハンケル表からの最小線形実現復元と有界長同型比較）IR と検証。

use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::ir::validate::{
    ProvenancePolicy, TaskHeader, ValidationCtx, ValidationError, require_non_empty,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HankelLawKind {
    State,
    Input,
    Output,
    Io,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelSortSpec {
    pub name: String,
    pub state_dim: usize,
    pub input_dim: usize,
    pub output_dim: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelOpSpec {
    pub name: String,
    pub src: String,
    pub dst: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelLawTermSpec {
    pub negated: bool,
    pub coeff: ScalarLit,
    pub path: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelLawSpec {
    pub name: String,
    pub kind: HankelLawKind,
    pub src: String,
    pub dst: String,
    pub terms: Vec<HankelLawTermSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelTableEntrySpec {
    pub path: Vec<String>,
    pub src: String,
    pub dst: String,
    pub matrix: Vec<Vec<ScalarLit>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelRealizationBodySpec {
    pub inputs: BTreeMap<String, Vec<Vec<ScalarLit>>>,
    pub outputs: BTreeMap<String, Vec<Vec<ScalarLit>>>,
    pub op_matrices: BTreeMap<String, Vec<Vec<ScalarLit>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelCompareSpec {
    pub left: HankelRealizationBodySpec,
    pub right: HankelRealizationBodySpec,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelTaskSpec {
    pub name: String,
    pub coeff_domain: CoeffDomain,
    pub unobserved_slots: Vec<String>,
    pub nonlinear_out_of_scope: bool,
    pub sorts: Vec<HankelSortSpec>,
    pub ops: Vec<HankelOpSpec>,
    pub laws: Vec<HankelLawSpec>,
    pub hankel_table: Option<Vec<HankelTableEntrySpec>>,
    pub minimality_check: Option<HankelRealizationBodySpec>,
    pub compare_realizations: Option<HankelCompareSpec>,
}

/// 検証済み 第23章 §23.4 `hankel_realization` タスク。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedHankelTask {
    spec: HankelTaskSpec,
    provenance: Provenance,
}

impl CheckedHankelTask {
    pub fn header(&self) -> TaskHeader {
        TaskHeader {
            name: self.spec.name.clone(),
            coeff_domain: Some(self.spec.coeff_domain.clone()),
            provenance: self.provenance.clone(),
        }
    }

    pub fn spec(&self) -> &HankelTaskSpec {
        &self.spec
    }

    pub fn provenance(&self) -> &Provenance {
        &self.provenance
    }

    pub fn coeff_domain(&self) -> &CoeffDomain {
        &self.spec.coeff_domain
    }
}

fn err(msg: impl Into<String>) -> ValidationError {
    ValidationError::ConversionError { detail: msg.into() }
}

fn validate_path(
    path: &[String],
    src: &str,
    dst: &str,
    sort_names: &BTreeSet<&str>,
    op_map: &BTreeMap<&str, (&str, &str)>,
    label: &str,
) -> Result<(), ValidationError> {
    if !sort_names.contains(src) {
        return Err(err(format!("{label}: unknown source sort `{src}`")));
    }
    if !sort_names.contains(dst) {
        return Err(err(format!("{label}: unknown target sort `{dst}`")));
    }
    if path.is_empty() {
        if src != dst {
            return Err(err(format!(
                "{label}: empty path requires src == dst (`{src}` != `{dst}`)"
            )));
        }
        return Ok(());
    }
    let mut cur = src;
    for op_name in path.iter().rev() {
        let Some(&(os, od)) = op_map.get(op_name.as_str()) else {
            return Err(err(format!("{label}: unknown op `{op_name}`")));
        };
        if os != cur {
            return Err(err(format!(
                "{label}: op `{op_name}` ({os} -> {od}) expects input sort `{cur}`"
            )));
        }
        cur = od;
    }
    if cur != dst {
        return Err(err(format!(
            "{label}: composed output sort `{cur}` != declared `{dst}`"
        )));
    }
    Ok(())
}

fn validate_matrix_shape(
    vctx: &ValidationCtx<'_>,
    mat: &[Vec<ScalarLit>],
    rows: usize,
    cols: usize,
    label: &str,
) -> Result<(), ValidationError> {
    if mat.len() != rows {
        return Err(err(format!(
            "{label}: row count {} != expected {rows}",
            mat.len()
        )));
    }
    for (idx, r) in mat.iter().enumerate() {
        if r.len() != cols {
            return Err(err(format!(
                "{label}: row {idx} length {} != expected {cols}",
                r.len()
            )));
        }
        for (cidx, cell) in r.iter().enumerate() {
            vctx.check_scalar(cell, &format!("{label}[{idx}][{cidx}]"))?;
        }
    }
    Ok(())
}

fn validate_body(
    vctx: &ValidationCtx<'_>,
    body: &HankelRealizationBodySpec,
    sort_map: &BTreeMap<&str, &HankelSortSpec>,
    op_map: &BTreeMap<&str, (&str, &str)>,
    label: &str,
) -> Result<(), ValidationError> {
    if body.inputs.len() != sort_map.len() {
        return Err(err(format!(
            "{label}: inputs count {} != declared sorts {}",
            body.inputs.len(),
            sort_map.len()
        )));
    }
    if body.outputs.len() != sort_map.len() {
        return Err(err(format!(
            "{label}: outputs count {} != declared sorts {}",
            body.outputs.len(),
            sort_map.len()
        )));
    }
    if body.op_matrices.len() != op_map.len() {
        return Err(err(format!(
            "{label}: op_matrices count {} != declared ops {}",
            body.op_matrices.len(),
            op_map.len()
        )));
    }
    for (s_name, s) in sort_map {
        let Some(inp) = body.inputs.get(*s_name) else {
            return Err(err(format!("{label}: missing input for sort `{s_name}`")));
        };
        validate_matrix_shape(
            vctx,
            inp,
            s.state_dim,
            s.input_dim,
            &format!("{label}.input `{s_name}`"),
        )?;
        let Some(out) = body.outputs.get(*s_name) else {
            return Err(err(format!("{label}: missing output for sort `{s_name}`")));
        };
        validate_matrix_shape(
            vctx,
            out,
            s.output_dim,
            s.state_dim,
            &format!("{label}.output `{s_name}`"),
        )?;
    }
    for (op_name, &(os, od)) in op_map {
        let Some(mat) = body.op_matrices.get(*op_name) else {
            return Err(err(format!("{label}: missing op_matrix `{op_name}`")));
        };
        validate_matrix_shape(
            vctx,
            mat,
            sort_map[od].state_dim,
            sort_map[os].state_dim,
            &format!("{label}.op_matrix `{op_name}`"),
        )?;
    }
    Ok(())
}

pub fn validate_hankel_task(
    spec: HankelTaskSpec,
    provenance: Provenance,
) -> Result<CheckedHankelTask, ValidationError> {
    let vctx = ValidationCtx::begin(
        "hankel_realization",
        &spec.name,
        Some(&spec.coeff_domain),
        &provenance,
        ProvenancePolicy::AllowEmpty,
    )?;
    for (idx, slot) in spec.unobserved_slots.iter().enumerate() {
        require_non_empty(slot, &vctx.label(&format!("unobserved_slots[{idx}]")))?;
    }
    if spec.sorts.is_empty() {
        return Err(err(format!(
            "hankel_realization `{}` requires at least one sort",
            spec.name
        )));
    }
    let mut sort_names = BTreeSet::new();
    let mut sort_map = BTreeMap::new();
    let mut total_n: usize = 0;
    for s in &spec.sorts {
        require_non_empty(&s.name, "hankel_realization sort.name")?;
        if !sort_names.insert(s.name.as_str()) {
            return Err(err(format!("duplicate sort `{}`", s.name)));
        }
        total_n = total_n
            .checked_add(s.state_dim)
            .ok_or_else(|| err("total state_dim N overflows"))?;
        sort_map.insert(s.name.as_str(), s);
    }
    if total_n == 0 {
        return Err(err("total state_dim N must be >= 1"));
    }
    let max_word_len = 2usize
        .checked_mul(total_n)
        .and_then(|v| v.checked_sub(1))
        .ok_or_else(|| err("2*N - 1 overflows"))?;

    let mut op_map = BTreeMap::new();
    for op in &spec.ops {
        require_non_empty(&op.name, "hankel_realization op.name")?;
        if !sort_names.contains(op.src.as_str()) || !sort_names.contains(op.dst.as_str()) {
            return Err(err(format!("op `{}` references unknown sort", op.name)));
        }
        if op_map
            .insert(op.name.as_str(), (op.src.as_str(), op.dst.as_str()))
            .is_some()
        {
            return Err(err(format!("duplicate op `{}`", op.name)));
        }
    }
    let mut law_names = BTreeSet::new();
    for law in &spec.laws {
        require_non_empty(&law.name, "hankel_realization law.name")?;
        if !law_names.insert(law.name.as_str()) {
            return Err(err(format!("duplicate law `{}`", law.name)));
        }
        if !sort_names.contains(law.src.as_str()) || !sort_names.contains(law.dst.as_str()) {
            return Err(err(format!("law `{}` references unknown sort", law.name)));
        }
        for (tidx, term) in law.terms.iter().enumerate() {
            vctx.check_scalar(
                &term.coeff,
                &format!("law `{}`.terms[{tidx}].coeff", law.name),
            )?;
            validate_path(
                &term.path,
                &law.src,
                &law.dst,
                &sort_names,
                &op_map,
                &format!("law `{}`", law.name),
            )?;
        }
    }
    if let Some(table) = &spec.hankel_table {
        let mut seen = BTreeSet::new();
        for entry in table {
            validate_path(
                &entry.path,
                &entry.src,
                &entry.dst,
                &sort_names,
                &op_map,
                "hankel_table entry",
            )?;
            if entry.path.len() > max_word_len {
                return Err(err(format!(
                    "hankel_table entry length {} exceeds 2*N - 1 = {max_word_len}",
                    entry.path.len()
                )));
            }
            if !seen.insert((entry.src.clone(), entry.dst.clone(), entry.path.clone())) {
                return Err(err("duplicate hankel_table path entry"));
            }
            let src_s = sort_map[entry.src.as_str()];
            let dst_s = sort_map[entry.dst.as_str()];
            validate_matrix_shape(
                &vctx,
                &entry.matrix,
                dst_s.output_dim,
                src_s.input_dim,
                "hankel_table entry",
            )?;
        }
    }
    if let Some(body) = &spec.minimality_check {
        validate_body(&vctx, body, &sort_map, &op_map, "minimality_check")?;
    }
    if let Some(cmp) = &spec.compare_realizations {
        validate_body(
            &vctx,
            &cmp.left,
            &sort_map,
            &op_map,
            "compare_realizations.left",
        )?;
        validate_body(
            &vctx,
            &cmp.right,
            &sort_map,
            &op_map,
            "compare_realizations.right",
        )?;
    }
    if spec.hankel_table.is_none()
        && spec.minimality_check.is_none()
        && spec.compare_realizations.is_none()
        && !spec.nonlinear_out_of_scope
    {
        return Err(err(format!(
            "hankel_realization `{}` has no analysis block",
            spec.name
        )));
    }

    Ok(CheckedHankelTask { spec, provenance })
}
