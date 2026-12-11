//! AAT 第16章 §16.12・付録 C §C.5–C.7（整数障害の有限素数冪判定・元の比較写像の零性反映・調和レギュレータ）IR と検証。

use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::ir::validate::{
    ProvenancePolicy, TaskHeader, ValidationCtx, ValidationError, require_non_empty,
};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntObsComplexSpec {
    pub name: String,
    pub dims: Vec<usize>,
    pub diffs: BTreeMap<usize, Vec<Vec<ScalarLit>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntObsRepairCheckSpec {
    pub degree: usize,
    pub cocycle: Vec<ScalarLit>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntObsZeroReflectionSpec {
    pub degree: usize,
    pub maps: BTreeMap<usize, Vec<Vec<ScalarLit>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntObsPeriodBoundSpec {
    pub degree: usize,
    pub cocycle: Option<Vec<ScalarLit>>,
    pub cycle_basis: Option<Vec<Vec<ScalarLit>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntObsTaskSpec {
    pub name: String,
    pub coeff_domain: CoeffDomain,
    pub unobserved_slots: Vec<String>,
    pub complex: IntObsComplexSpec,
    pub target_complex: Option<IntObsComplexSpec>,
    pub repair_check: Option<IntObsRepairCheckSpec>,
    pub zero_reflection: Option<IntObsZeroReflectionSpec>,
    pub period_bound: Option<IntObsPeriodBoundSpec>,
}

/// 検証済み 第16章 §16.12・付録 C `integer_obstruction` タスク。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedIntObsTask {
    spec: IntObsTaskSpec,
    provenance: Provenance,
}

impl CheckedIntObsTask {
    pub fn header(&self) -> TaskHeader {
        TaskHeader {
            name: self.spec.name.clone(),
            coeff_domain: Some(self.spec.coeff_domain.clone()),
            provenance: self.provenance.clone(),
        }
    }

    pub fn spec(&self) -> &IntObsTaskSpec {
        &self.spec
    }

    pub fn coeff_domain(&self) -> &CoeffDomain {
        &self.spec.coeff_domain
    }

    pub fn provenance(&self) -> &Provenance {
        &self.provenance
    }
}

fn err(msg: impl Into<String>) -> ValidationError {
    ValidationError::ConversionError { detail: msg.into() }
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

fn validate_complex(
    vctx: &ValidationCtx<'_>,
    c: &IntObsComplexSpec,
    label: &str,
) -> Result<(), ValidationError> {
    require_non_empty(&c.name, &format!("{label}.name"))?;
    if c.dims.is_empty() {
        return Err(err(format!("{label}: dims must not be empty")));
    }
    for (&k, mat) in &c.diffs {
        if k + 1 >= c.dims.len() {
            return Err(err(format!(
                "{label}: diff degree {k} out of range 0..{}",
                c.dims.len().saturating_sub(1)
            )));
        }
        validate_matrix_shape(
            vctx,
            mat,
            c.dims[k + 1],
            c.dims[k],
            &format!("{label}.diff degree {k}"),
        )?;
    }
    Ok(())
}

/// 生 IR の構造整合性を検証して `CheckedIntObsTask` を構築する。
pub fn validate_int_obs_task(
    spec: IntObsTaskSpec,
    provenance: Provenance,
) -> Result<CheckedIntObsTask, ValidationError> {
    let vctx = ValidationCtx::begin(
        "integer_obstruction",
        &spec.name,
        Some(&spec.coeff_domain),
        &provenance,
        ProvenancePolicy::AllowEmpty,
    )?;
    if spec.repair_check.is_none() && spec.zero_reflection.is_none() && spec.period_bound.is_none()
    {
        return Err(err(format!(
            "integer_obstruction `{}` requires at least one of `repair_check`, `zero_reflection`, `period_bound`",
            spec.name
        )));
    }
    validate_complex(
        &vctx,
        &spec.complex,
        &format!("integer_obstruction `{}` complex", spec.name),
    )?;
    if let Some(target) = &spec.target_complex {
        validate_complex(
            &vctx,
            target,
            &format!("integer_obstruction `{}` target_complex", spec.name),
        )?;
    }
    if let Some(rc) = &spec.repair_check {
        if rc.degree >= spec.complex.dims.len() {
            return Err(err(format!(
                "repair_check degree {} out of range for `{}`",
                rc.degree, spec.name
            )));
        }
        let expected_dim = spec.complex.dims[rc.degree];
        if rc.cocycle.len() != expected_dim {
            return Err(err(format!(
                "repair_check cocycle length {} != expected {expected_dim}",
                rc.cocycle.len()
            )));
        }
        for (idx, cell) in rc.cocycle.iter().enumerate() {
            vctx.check_scalar(cell, &format!("repair_check.cocycle[{idx}]"))?;
        }
    }
    if let Some(zr) = &spec.zero_reflection {
        let Some(target) = &spec.target_complex else {
            return Err(err(format!(
                "integer_obstruction `{}` `zero_reflection` requires `target_complex`",
                spec.name
            )));
        };
        if spec.complex.dims.len() != target.dims.len() {
            return Err(err(format!(
                "integer_obstruction `{}` complex length {} != target_complex length {}",
                spec.name,
                spec.complex.dims.len(),
                target.dims.len()
            )));
        }
        if zr.degree >= spec.complex.dims.len() {
            return Err(err(format!(
                "zero_reflection degree {} out of range for `{}`",
                zr.degree, spec.name
            )));
        }
        for (&k, mat) in &zr.maps {
            if k >= spec.complex.dims.len() {
                return Err(err(format!(
                    "zero_reflection map degree {k} out of range for `{}`",
                    spec.name
                )));
            }
            validate_matrix_shape(
                &vctx,
                mat,
                target.dims[k],
                spec.complex.dims[k],
                &format!("zero_reflection map degree {k}"),
            )?;
        }
    }
    if let Some(pb) = &spec.period_bound {
        if pb.degree >= spec.complex.dims.len() {
            return Err(err(format!(
                "period_bound degree {} out of range for `{}`",
                pb.degree, spec.name
            )));
        }
        let expected_dim = spec.complex.dims[pb.degree];
        if let Some(z) = &pb.cocycle {
            if z.len() != expected_dim {
                return Err(err(format!(
                    "period_bound cocycle length {} != expected {expected_dim}",
                    z.len()
                )));
            }
            for (idx, cell) in z.iter().enumerate() {
                vctx.check_scalar(cell, &format!("period_bound.cocycle[{idx}]"))?;
            }
        }
        if let Some(basis) = &pb.cycle_basis {
            for (idx, c) in basis.iter().enumerate() {
                if c.len() != expected_dim {
                    return Err(err(format!(
                        "period_bound cycle_basis[{idx}] length {} != expected {expected_dim}",
                        c.len()
                    )));
                }
                for (jidx, cell) in c.iter().enumerate() {
                    vctx.check_scalar(cell, &format!("period_bound.cycle_basis[{idx}][{jidx}]"))?;
                }
            }
        }
    }
    Ok(CheckedIntObsTask { spec, provenance })
}
