//! `shigure integer_obstruction` 宣言（AAT 第16章 §16.12・付録 C §C.5–C.7）の静的意味検査。

use super::ast_ch16::*;
use super::ast_phase3::{RawMemberCoordValue, ShigureMemberCoordValue};
use super::check::{CResult, CoordCheckCtx, check_coeff_domain, check_member_coord_value};
use super::check_phase4_lift_artin::{check_p4_origins, p4_type_err};
use super::*;
use crate::law::ast::Span;
use crate::law::check::{Checker, duplicate};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::InputError;
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, HashSet};

pub(super) fn check_all_ch16_tasks<E: InputError>(
    checker: &Checker<'_, E>,
    out: &mut CheckedShigureDecls,
    control: &Control,
) -> CResult<(), E> {
    let readings = checker.ast.clone();
    for (r_idx, r) in readings.iter().enumerate() {
        for d in &r.shigure_decls {
            if let ShigureDeclAst::IntegerObstruction(raw) = d {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                let checked =
                    check_integer_obstruction(raw.as_ref(), r_idx, &r.name.name, checker, control)?;
                out.integer_obstruction_tasks
                    .insert(checked.name.clone(), checked);
            }
        }
    }
    Ok(())
}

fn as_concrete_int(val: &ShigureMemberCoordValue) -> Option<&BigInt> {
    match val {
        ShigureMemberCoordValue::Literal(ShigureScalarLit::Int(n)) => Some(n),
        _ => None,
    }
}

fn concrete_int_vec(vec: &[ShigureMemberCoordValue]) -> Option<Vec<BigInt>> {
    vec.iter().map(|v| as_concrete_int(v).cloned()).collect()
}

fn concrete_int_matrix(mat: &[Vec<ShigureMemberCoordValue>]) -> Option<Vec<Vec<BigInt>>> {
    mat.iter().map(|row| concrete_int_vec(row)).collect()
}

fn zero_z_matrix(rows: usize, cols: usize) -> Vec<Vec<BigInt>> {
    vec![vec![BigInt::zero(); cols]; rows]
}

fn z_mat_mul_is_zero(a: &[Vec<BigInt>], b: &[Vec<BigInt>]) -> bool {
    z_mat_mul(a, b)
        .iter()
        .all(|row| row.iter().all(BigInt::is_zero))
}

fn z_mat_mul(a: &[Vec<BigInt>], b: &[Vec<BigInt>]) -> Vec<Vec<BigInt>> {
    let cols_b = b.first().map_or(0, Vec::len);
    let mut out = zero_z_matrix(a.len(), cols_b);
    for (out_row, a_row) in out.iter_mut().zip(a.iter()) {
        for (c, cell) in out_row.iter_mut().enumerate() {
            let mut acc = BigInt::zero();
            for (k, a_val) in a_row.iter().enumerate() {
                acc += a_val * &b[k][c];
            }
            *cell = acc;
        }
    }
    out
}

fn z_mat_vec_is_zero(mat: &[Vec<BigInt>], v: &[BigInt]) -> bool {
    mat.iter().all(|row| {
        row.iter()
            .zip(v)
            .fold(BigInt::zero(), |acc, (a, b)| acc + a * b)
            .is_zero()
    })
}

fn z_transpose_vec_is_zero(mat: &[Vec<BigInt>], v: &[BigInt]) -> bool {
    let cols = mat.first().map_or(0, Vec::len);
    (0..cols).all(|c| {
        mat.iter()
            .zip(v)
            .fold(BigInt::zero(), |acc, (row, x)| acc + &row[c] * x)
            .is_zero()
    })
}

fn check_vector_values<E: InputError>(
    vec: &[RawMemberCoordValue],
    expected_len: usize,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    control: &Control,
    span: Span,
    label: &str,
) -> CResult<Vec<ShigureMemberCoordValue>, E> {
    if vec.len() != expected_len {
        return p4_type_err(
            span,
            format!(
                "{label} vector has length {}, expected {expected_len}",
                vec.len()
            ),
        );
    }
    let mut out = Vec::with_capacity(expected_len);
    for val in vec {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        out.push(check_member_coord_value(val, coord_ctx, span)?);
    }
    Ok(out)
}

fn check_matrix_values<E: InputError>(
    rows: &[Vec<RawMemberCoordValue>],
    expected_rows: usize,
    expected_cols: usize,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    control: &Control,
    span: Span,
    label: &str,
) -> CResult<Vec<Vec<ShigureMemberCoordValue>>, E> {
    if rows.len() != expected_rows {
        return p4_type_err(
            span,
            format!(
                "{label} matrix has {} rows, expected {expected_rows}",
                rows.len()
            ),
        );
    }
    let mut out = Vec::with_capacity(expected_rows);
    for (r_idx, row) in rows.iter().enumerate() {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if row.len() != expected_cols {
            return p4_type_err(
                span,
                format!(
                    "{label} matrix row {r_idx} has {} cols, expected {expected_cols}",
                    row.len()
                ),
            );
        }
        let mut out_row = Vec::with_capacity(expected_cols);
        for cell in row {
            out_row.push(check_member_coord_value(cell, coord_ctx, span)?);
        }
        out.push(out_row);
    }
    Ok(out)
}

fn check_complex<E: InputError>(
    raw: &RawIntObsComplexSpec,
    block_label: &str,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    control: &Control,
) -> CResult<ShigureIntObsComplexSpec, E> {
    if raw.dims.is_empty() {
        return p4_type_err(raw.span, format!("{block_label} `dims` must be non-empty"));
    }
    let mut diffs = BTreeMap::new();
    for d in &raw.diffs {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if d.degree + 1 >= raw.dims.len() {
            return p4_type_err(
                d.span,
                format!(
                    "{block_label} `diff {}` exceeds max differential degree {}",
                    d.degree,
                    raw.dims.len().saturating_sub(2)
                ),
            );
        }
        if diffs.contains_key(&d.degree) {
            return duplicate(
                d.span,
                format!("duplicate `diff {}` in {block_label}", d.degree),
            );
        }
        let expected_rows = raw.dims[d.degree + 1];
        let expected_cols = raw.dims[d.degree];
        let checked = check_matrix_values(
            &d.matrix,
            expected_rows,
            expected_cols,
            coord_ctx,
            control,
            d.span,
            &format!("{block_label} `diff {}`", d.degree),
        )?;
        diffs.insert(d.degree, checked);
    }

    // Cochain condition d^{k+1} d^k == 0 whenever both adjacent differentials are concrete Z
    if raw.dims.len() >= 3 {
        for k in 0..=raw.dims.len() - 3 {
            let dk = match diffs.get(&k) {
                Some(m) => concrete_int_matrix(m),
                None => Some(zero_z_matrix(raw.dims[k + 1], raw.dims[k])),
            };
            let dk1 = match diffs.get(&(k + 1)) {
                Some(m) => concrete_int_matrix(m),
                None => Some(zero_z_matrix(raw.dims[k + 2], raw.dims[k + 1])),
            };
            if let (Some(a), Some(b)) = (dk1, dk)
                && !z_mat_mul_is_zero(&a, &b)
            {
                return p4_type_err(
                    raw.span,
                    format!(
                        "{block_label} violates cochain condition d^{} * d^{} != 0",
                        k + 1,
                        k
                    ),
                );
            }
        }
    }

    Ok(ShigureIntObsComplexSpec {
        name: raw.name.name.clone(),
        dims: raw.dims.clone(),
        diffs,
        span: raw.span,
    })
}

fn check_integer_obstruction<E: InputError>(
    raw: &RawIntObsTask,
    r_idx: usize,
    reading_name: &str,
    checker: &Checker<'_, E>,
    control: &Control,
) -> CResult<ShigureIntObsTask, E> {
    let full_name = crate::law::check::full(reading_name, &[&raw.name.name]);
    let context = format!("`shigure integer_obstruction` `{}`", raw.name.name);
    let coeff_domain = match &raw.domain {
        Some(dom) => check_coeff_domain(dom, control)?,
        None => ShigureCoeffDomain::Z,
    };
    let origins = check_p4_origins(&raw.origins, raw.span, &context)?;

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
        if !seen_coords.insert(c.id.name.as_str()) {
            return duplicate(
                c.id.span,
                format!("duplicate coord `{}` in {context}", c.id.name),
            );
        }
        let val = check_member_coord_value(&c.value, &coord_ctx, c.span)?;
        observed_coords.push(ShigureIntObsCoordSpec {
            id: c.id.name.clone(),
            value: val,
            span: c.span,
        });
    }

    let complex = check_complex(&raw.complex, "`complex`", &coord_ctx, control)?;
    let target_complex = match &raw.target_complex {
        Some(tc) => Some(check_complex(tc, "`target_complex`", &coord_ctx, control)?),
        None => None,
    };

    let get_diff_z = |c: &ShigureIntObsComplexSpec, deg: usize| -> Option<Vec<Vec<BigInt>>> {
        if deg + 1 >= c.dims.len() {
            return None;
        }
        match c.diffs.get(&deg) {
            Some(m) => concrete_int_matrix(m),
            None => Some(zero_z_matrix(c.dims[deg + 1], c.dims[deg])),
        }
    };

    let repair_check = match &raw.repair_check {
        Some(rc) => {
            if rc.degree >= complex.dims.len() {
                return p4_type_err(
                    rc.span,
                    format!(
                        "`repair_check` degree {} out of bounds for `complex` (len {})",
                        rc.degree,
                        complex.dims.len()
                    ),
                );
            }
            let cocycle = check_vector_values(
                &rc.cocycle,
                complex.dims[rc.degree],
                &coord_ctx,
                control,
                rc.span,
                "`repair_check` `cocycle`",
            )?;
            if rc.degree + 1 < complex.dims.len()
                && let (Some(dn), Some(z)) =
                    (get_diff_z(&complex, rc.degree), concrete_int_vec(&cocycle))
                && !z_mat_vec_is_zero(&dn, &z)
            {
                return p4_type_err(
                    rc.span,
                    format!("`repair_check` cocycle violates d^{} z != 0", rc.degree),
                );
            }
            Some(ShigureIntObsRepairCheckSpec {
                degree: rc.degree,
                cocycle,
                span: rc.span,
            })
        }
        None => None,
    };

    let zero_reflection = match &raw.zero_reflection {
        Some(zr) => {
            let Some(tc) = &target_complex else {
                return p4_type_err(
                    zr.span,
                    "`zero_reflection` requires `target_complex` declaration",
                );
            };
            if complex.dims.len() != tc.dims.len() {
                return p4_type_err(
                    zr.span,
                    format!(
                        "`zero_reflection` requires `complex` and `target_complex` of equal length ({} != {})",
                        complex.dims.len(),
                        tc.dims.len()
                    ),
                );
            }
            if zr.degree >= complex.dims.len() || zr.degree >= tc.dims.len() {
                return p4_type_err(
                    zr.span,
                    format!(
                        "`zero_reflection` degree {} out of bounds for complexes ({}, {})",
                        zr.degree,
                        complex.dims.len(),
                        tc.dims.len()
                    ),
                );
            }
            let mut maps = BTreeMap::new();
            for m in &zr.maps {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                if m.degree >= complex.dims.len() || m.degree >= tc.dims.len() {
                    return p4_type_err(
                        m.span,
                        format!("`zero_reflection` `map {}` degree out of bounds", m.degree),
                    );
                }
                if maps.contains_key(&m.degree) {
                    return duplicate(
                        m.span,
                        format!("duplicate `map {}` in `zero_reflection`", m.degree),
                    );
                }
                let checked = check_matrix_values(
                    &m.matrix,
                    tc.dims[m.degree],
                    complex.dims[m.degree],
                    &coord_ctx,
                    control,
                    m.span,
                    &format!("`zero_reflection` `map {}`", m.degree),
                )?;
                maps.insert(m.degree, checked);
            }
            // Chain map check: F^{k+1} d_C^k == d_D^k F^k for all adjacent k, k+1
            let max_adj = complex.dims.len().min(tc.dims.len());
            if max_adj >= 2 {
                for k in 0..=max_adj - 2 {
                    let fk = match maps.get(&k) {
                        Some(m) => concrete_int_matrix(m),
                        None => Some(zero_z_matrix(tc.dims[k], complex.dims[k])),
                    };
                    let fk1 = match maps.get(&(k + 1)) {
                        Some(m) => concrete_int_matrix(m),
                        None => Some(zero_z_matrix(tc.dims[k + 1], complex.dims[k + 1])),
                    };
                    let dck = get_diff_z(&complex, k);
                    let ddk = get_diff_z(tc, k);
                    if let (Some(fk_z), Some(fk1_z), Some(dc_z), Some(dd_z)) = (fk, fk1, dck, ddk)
                        && z_mat_mul(&fk1_z, &dc_z) != z_mat_mul(&dd_z, &fk_z)
                    {
                        return p4_type_err(
                            zr.span,
                            format!(
                                "`zero_reflection` violates chain map condition F^{} d_C^{} != d_D^{} F^{}",
                                k + 1,
                                k,
                                k,
                                k
                            ),
                        );
                    }
                }
            }
            Some(ShigureIntObsZeroReflectionSpec {
                degree: zr.degree,
                maps,
                span: zr.span,
            })
        }
        None => None,
    };

    let period_bound = match &raw.period_bound {
        Some(pb) => {
            if pb.degree >= complex.dims.len() {
                return p4_type_err(
                    pb.span,
                    format!(
                        "`period_bound` degree {} out of bounds for `complex` (len {})",
                        pb.degree,
                        complex.dims.len()
                    ),
                );
            }
            let cocycle = match &pb.cocycle {
                Some(raw_vec) => {
                    let v = check_vector_values(
                        raw_vec,
                        complex.dims[pb.degree],
                        &coord_ctx,
                        control,
                        pb.span,
                        "`period_bound` `cocycle`",
                    )?;
                    if pb.degree + 1 < complex.dims.len()
                        && let (Some(dn), Some(z)) =
                            (get_diff_z(&complex, pb.degree), concrete_int_vec(&v))
                        && !z_mat_vec_is_zero(&dn, &z)
                    {
                        return p4_type_err(
                            pb.span,
                            format!("`period_bound` cocycle violates d^{} z != 0", pb.degree),
                        );
                    }
                    Some(v)
                }
                None => None,
            };
            let cycle_basis = match &pb.cycle_basis {
                Some(raw_mat) => {
                    let dim_n = complex.dims[pb.degree];
                    let checked = check_matrix_values(
                        raw_mat,
                        raw_mat.len(),
                        dim_n,
                        &coord_ctx,
                        control,
                        pb.span,
                        "`period_bound` `cycle_basis`",
                    )?;
                    if pb.degree >= 1
                        && let (Some(d_prev), Some(rows_z)) = (
                            get_diff_z(&complex, pb.degree - 1),
                            concrete_int_matrix(&checked),
                        )
                    {
                        for (idx, c_vec) in rows_z.iter().enumerate() {
                            if !z_transpose_vec_is_zero(&d_prev, c_vec) {
                                return p4_type_err(
                                    pb.span,
                                    format!(
                                        "`period_bound` cycle_basis[{idx}] violates (d^{})^T c != 0",
                                        pb.degree - 1
                                    ),
                                );
                            }
                        }
                    }
                    Some(checked)
                }
                None => None,
            };
            Some(ShigureIntObsPeriodBoundSpec {
                degree: pb.degree,
                cocycle,
                cycle_basis,
                span: pb.span,
            })
        }
        None => None,
    };

    Ok(ShigureIntObsTask {
        name: full_name,
        reading: reading_name.to_owned(),
        coeff_domain,
        origins,
        observed_coords,
        complex,
        target_complex,
        repair_check,
        zero_reflection,
        period_bound,
        span: raw.span,
    })
}

#[cfg(test)]
mod tests {
    use crate::definition::check_definitions;
    use crate::law::check_law;

    fn sample_defs() -> (crate::definition::CheckedDefinitions, String) {
        let defs_json = br#"{
          "format": "archsig.atom-definition/1",
          "semantics": "archsig/0.6.0",
          "vocabularies": [{
            "semantics": "archsig/0.6.0",
            "namespace": "M",
            "version": "1",
            "dependencies": [],
            "declarations": []
          }]
        }"#;
        let defs = check_definitions(&[("def", defs_json.as_slice())]).unwrap();
        let digest = defs.vocabularies()["M"].digest.clone();
        (defs, digest)
    }

    fn wrap(digest: &str, body: &str) -> String {
        format!(
            "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch16R {{\n  use vocabulary M version \"1\" digest \"{digest}\";\n  {body}\n}}"
        )
    }

    #[test]
    fn ch16_parses_valid_ex1630_and_triangle() {
        let (defs, digest) = sample_defs();
        let law = wrap(
            &digest,
            r#"
  shigure integer_obstruction Ex1630 {
    domain Z;
    origin static_analysis "src/c.rs";
    complex Cs {
      dims [0, 1, 1];
      diff 1 = [[-2]];
    }
    target_complex Ct {
      dims [0, 1, 1];
      diff 1 = [[-2]];
    }
    repair_check {
      degree 2;
      cocycle [1];
    }
    zero_reflection {
      degree 2;
      map 1 = [[2]];
      map 2 = [[2]];
    }
    period_bound {
      degree 2;
      cocycle [1];
    }
  }
"#,
        );
        let checked = check_law(law.as_bytes(), &defs).expect("valid ch16 integer_obstruction");
        let task = &checked.shigure().integer_obstruction_tasks["Ch16R.Ex1630"];
        assert_eq!(task.complex.dims, vec![0, 1, 1]);
        assert!(task.repair_check.is_some());
        assert!(task.zero_reflection.is_some());
        assert!(task.period_bound.is_some());
    }

    #[test]
    fn ch16_rejects_cochain_chain_map_cocycle_and_injection_violations() {
        let (defs, digest) = sample_defs();
        for (bad, expect_substr) in [
            (
                r#"shigure integer_obstruction BadCochain {
                    origin static_analysis "a.rs";
                    complex C { dims [1, 1, 1]; diff 0 = [[1]]; diff 1 = [[1]]; }
                    repair_check { degree 1; cocycle [0]; }
                }"#,
                "cochain condition",
            ),
            (
                r#"shigure integer_obstruction BadChainMap {
                    origin static_analysis "a.rs";
                    complex C { dims [1, 1]; diff 0 = [[2]]; }
                    target_complex D { dims [1, 1]; diff 0 = [[3]]; }
                    zero_reflection { degree 1; map 0 = [[1]]; map 1 = [[1]]; }
                }"#,
                "chain map condition",
            ),
            (
                r#"shigure integer_obstruction BadCocycle {
                    origin static_analysis "a.rs";
                    complex C { dims [1, 1, 1]; diff 0 = [[0]]; diff 1 = [[2]]; }
                    repair_check { degree 1; cocycle [1]; }
                }"#,
                "d^1 z != 0",
            ),
            (
                r#"shigure integer_obstruction BadMissingTarget {
                    origin static_analysis "a.rs";
                    complex C { dims [1, 1]; }
                    zero_reflection { degree 1; map 1 = [[1]]; }
                }"#,
                "target_complex",
            ),
            (
                r#"shigure integer_obstruction BadInj {
                    origin static_analysis "a.rs";
                    complex g_n { dims [1]; }
                    period_bound { degree 0; }
                }"#,
                "conclusion injection",
            ),
            (
                r#"shigure integer_obstruction BadTargetLen {
                    origin static_analysis "a.rs";
                    complex C { dims [1, 1]; diff 0 = [[2]]; }
                    target_complex D { dims [1, 1, 1]; diff 0 = [[2]]; diff 1 = [[0]]; }
                    zero_reflection { degree 1; map 0 = [[1]]; map 1 = [[1]]; }
                }"#,
                "equal length",
            ),
        ] {
            let err = check_law(wrap(&digest, bad).as_bytes(), &defs)
                .expect_err("invalid ch16 declaration must fail");
            assert!(
                format!("{err:?}").contains(expect_substr),
                "missing `{expect_substr}` in `{err:?}` for:\n{bad}"
            );
        }
    }
}
