//! `shigure hankel_realization` 宣言（AAT 第23章 §23.4）の静的意味検査。

use super::ast_ch23::*;
use super::ast_phase3::{RawMemberCoordValue, ShigureMemberCoordValue};
use super::check::{CResult, CoordCheckCtx, check_coeff_domain, check_member_coord_value};
use super::check_phase4_lift_artin::{check_p4_origins, p4_type_err};
use super::*;
use crate::law::ast::{Ident, Span};
use crate::law::check::{Checker, duplicate, reference};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::InputError;
use std::collections::{BTreeMap, HashMap, HashSet};

pub(super) fn check_all_ch23_tasks<E: InputError>(
    checker: &Checker<'_, E>,
    out: &mut CheckedShigureDecls,
    control: &Control,
) -> CResult<(), E> {
    let readings = checker.ast.clone();
    for (r_idx, r) in readings.iter().enumerate() {
        for d in &r.shigure_decls {
            if let ShigureDeclAst::HankelRealization(raw) = d {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                let checked =
                    check_hankel_realization(raw.as_ref(), r_idx, &r.name.name, checker, control)?;
                out.hankel_realization_tasks
                    .insert(checked.name.clone(), checked);
            }
        }
    }
    Ok(())
}

fn check_hankel_realization<E: InputError>(
    raw: &RawHankelRealizationTask,
    r_idx: usize,
    reading_name: &str,
    checker: &Checker<'_, E>,
    control: &Control,
) -> CResult<ShigureHankelRealizationTask, E> {
    let full_name = crate::law::check::full(reading_name, &[&raw.name.name]);
    let context = format!("`shigure hankel_realization` `{}`", raw.name.name);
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
        observed_coords.push(ShigureHankelCoordSpec {
            id: c.id.name.clone(),
            value: val,
            span: c.span,
        });
    }

    let mut sort_map: HashMap<&str, &RawHankelSortDecl> = HashMap::new();
    let mut sorts = Vec::with_capacity(raw.sorts.len());
    let mut total_n: usize = 0;
    for s in &raw.sorts {
        if sort_map.contains_key(s.name.name.as_str()) {
            return duplicate(
                s.name.span,
                format!("duplicate sort `{}` in {context}", s.name.name),
            );
        }
        let Some(next_n) = total_n.checked_add(s.state_dim) else {
            return p4_type_err(s.span, format!("total state_dim overflows in {context}"));
        };
        total_n = next_n;
        sort_map.insert(s.name.name.as_str(), s);
        sorts.push(ShigureHankelSortDecl {
            name: s.name.name.clone(),
            state_dim: s.state_dim,
            input_dim: s.input_dim,
            output_dim: s.output_dim,
            span: s.span,
        });
    }
    if total_n == 0 {
        return p4_type_err(
            raw.span,
            format!("{context} requires total state_dim N >= 1"),
        );
    }

    let mut op_map: HashMap<&str, (&str, &str)> = HashMap::new();
    let mut ops = Vec::with_capacity(raw.ops.len());
    for op in &raw.ops {
        if op_map.contains_key(op.name.name.as_str()) {
            return duplicate(
                op.name.span,
                format!("duplicate op `{}` in {context}", op.name.name),
            );
        }
        if !sort_map.contains_key(op.src.name.as_str()) {
            return reference(
                op.src.span,
                format!(
                    "unknown source sort `{}` on op `{}`",
                    op.src.name, op.name.name
                ),
            );
        }
        if !sort_map.contains_key(op.dst.name.as_str()) {
            return reference(
                op.dst.span,
                format!(
                    "unknown target sort `{}` on op `{}`",
                    op.dst.name, op.name.name
                ),
            );
        }
        op_map.insert(
            op.name.name.as_str(),
            (op.src.name.as_str(), op.dst.name.as_str()),
        );
        ops.push(ShigureHankelOpDecl {
            name: op.name.name.clone(),
            src: op.src.name.clone(),
            dst: op.dst.name.clone(),
            span: op.span,
        });
    }

    let laws = check_laws(&raw.laws, &sort_map, &op_map, &coord_ctx, control, &context)?;

    let Some(max_word_len) = 2usize.checked_mul(total_n).and_then(|v| v.checked_sub(1)) else {
        return p4_type_err(raw.span, format!("2*N - 1 overflows in {context}"));
    };

    let hankel_table = match &raw.hankel_table {
        Some(entries) => Some(check_hankel_table(
            entries,
            &sort_map,
            &op_map,
            max_word_len,
            &coord_ctx,
            control,
        )?),
        None => None,
    };

    let minimality_check = match &raw.minimality_check {
        Some(body) => Some(check_body(
            body,
            "`minimality_check`",
            &sort_map,
            &op_map,
            &coord_ctx,
            control,
        )?),
        None => None,
    };

    let compare_realizations = match &raw.compare_realizations {
        Some(cmp) => Some(ShigureHankelCompareSpec {
            left: check_body(
                &cmp.left,
                "`compare_realizations` `left`",
                &sort_map,
                &op_map,
                &coord_ctx,
                control,
            )?,
            right: check_body(
                &cmp.right,
                "`compare_realizations` `right`",
                &sort_map,
                &op_map,
                &coord_ctx,
                control,
            )?,
            span: cmp.span,
        }),
        None => None,
    };

    Ok(ShigureHankelRealizationTask {
        name: full_name,
        reading: reading_name.to_owned(),
        coeff_domain,
        origins,
        observed_coords,
        nonlinear_out_of_scope: raw.nonlinear_out_of_scope,
        sorts,
        ops,
        laws,
        hankel_table,
        minimality_check,
        compare_realizations,
        span: raw.span,
    })
}

fn check_typed_path<E: InputError>(
    path: &[Ident],
    src: &Ident,
    dst: &Ident,
    sort_map: &HashMap<&str, &RawHankelSortDecl>,
    op_map: &HashMap<&str, (&str, &str)>,
    span: Span,
    label: &str,
) -> CResult<Vec<String>, E> {
    if !sort_map.contains_key(src.name.as_str()) {
        return reference(
            src.span,
            format!("unknown source sort `{}` in {label}", src.name),
        );
    }
    if !sort_map.contains_key(dst.name.as_str()) {
        return reference(
            dst.span,
            format!("unknown target sort `{}` in {label}", dst.name),
        );
    }
    if path.is_empty() {
        if src.name != dst.name {
            return p4_type_err(
                span,
                format!(
                    "empty path in {label} requires identical source `{}` and target `{}`",
                    src.name, dst.name
                ),
            );
        }
        return Ok(Vec::new());
    }
    // Setting 23.7: T_{vw} = T_v ∘ T_w, so `[e_0, ..., e_{k-1}]` applies `e_{k-1}` first at `src`
    // and finishes with `e_0` reaching `dst`.
    let mut names = Vec::with_capacity(path.len());
    let mut cur_sort = src.name.as_str();
    for id in path.iter().rev() {
        let Some(&(op_src, op_dst)) = op_map.get(id.name.as_str()) else {
            return reference(id.span, format!("unknown op `{}` in {label}", id.name));
        };
        if op_src != cur_sort {
            return p4_type_err(
                id.span,
                format!(
                    "op `{}` ({op_src} -> {op_dst}) in {label} expects input sort `{cur_sort}` (functional composition T_v o T_w)",
                    id.name
                ),
            );
        }
        cur_sort = op_dst;
    }
    if cur_sort != dst.name {
        return p4_type_err(
            span,
            format!(
                "path output sort `{cur_sort}` does not match declared target `{}` in {label}",
                dst.name
            ),
        );
    }
    for id in path {
        names.push(id.name.clone());
    }
    Ok(names)
}

fn check_laws<E: InputError>(
    raw_laws: &[RawHankelLawDecl],
    sort_map: &HashMap<&str, &RawHankelSortDecl>,
    op_map: &HashMap<&str, (&str, &str)>,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    control: &Control,
    context: &str,
) -> CResult<Vec<ShigureHankelLawDecl>, E> {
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
        let label = format!("law `{}`", l.name.name);
        if !sort_map.contains_key(l.src.name.as_str()) {
            return reference(
                l.src.span,
                format!("unknown source sort `{}` in {label}", l.src.name),
            );
        }
        if !sort_map.contains_key(l.dst.name.as_str()) {
            return reference(
                l.dst.span,
                format!("unknown target sort `{}` in {label}", l.dst.name),
            );
        }
        let mut terms = Vec::with_capacity(l.terms.len());
        for t in &l.terms {
            let path = check_typed_path(&t.path, &l.src, &l.dst, sort_map, op_map, t.span, &label)?;
            let val = check_member_coord_value(
                &RawMemberCoordValue::Literal(t.coeff.clone()),
                coord_ctx,
                t.span,
            )?;
            let ShigureMemberCoordValue::Literal(lit) = val else {
                return p4_type_err(t.span, "expected scalar literal in law term");
            };
            terms.push(ShigureHankelLawTerm {
                negated: t.negated,
                coeff: lit,
                path,
                span: t.span,
            });
        }
        out.push(ShigureHankelLawDecl {
            name: l.name.name.clone(),
            kind: l.kind,
            src: l.src.name.clone(),
            dst: l.dst.name.clone(),
            terms,
            span: l.span,
        });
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

fn check_hankel_table<E: InputError>(
    entries: &[RawHankelTableEntry],
    sort_map: &HashMap<&str, &RawHankelSortDecl>,
    op_map: &HashMap<&str, (&str, &str)>,
    max_word_len: usize,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    control: &Control,
) -> CResult<Vec<ShigureHankelTableEntry>, E> {
    let mut seen: HashSet<(&str, &str, Vec<String>)> = HashSet::new();
    let mut out = Vec::with_capacity(entries.len());
    for entry in entries {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        let path = check_typed_path(
            &entry.path,
            &entry.src,
            &entry.dst,
            sort_map,
            op_map,
            entry.span,
            "`hankel_table` entry",
        )?;
        if path.len() > max_word_len {
            return p4_type_err(
                entry.span,
                format!(
                    "`hankel_table` entry length {} exceeds 2*N - 1 = {max_word_len}",
                    path.len()
                ),
            );
        }
        if !seen.insert((
            entry.src.name.as_str(),
            entry.dst.name.as_str(),
            path.clone(),
        )) {
            return duplicate(
                entry.span,
                format!(
                    "duplicate `hankel_table` entry for path [{}] : {} -> {}",
                    path.join(", "),
                    entry.src.name,
                    entry.dst.name
                ),
            );
        }
        let src_sort = sort_map[entry.src.name.as_str()];
        let dst_sort = sort_map[entry.dst.name.as_str()];
        let matrix = check_matrix_values(
            &entry.matrix,
            dst_sort.output_dim,
            src_sort.input_dim,
            coord_ctx,
            control,
            entry.span,
            &format!("`hankel_table` entry [{}]", path.join(", ")),
        )?;
        out.push(ShigureHankelTableEntry {
            path,
            src: entry.src.name.clone(),
            dst: entry.dst.name.clone(),
            matrix,
            span: entry.span,
        });
    }
    Ok(out)
}

fn check_body<E: InputError>(
    body: &RawHankelRealizationBody,
    label: &str,
    sort_map: &HashMap<&str, &RawHankelSortDecl>,
    op_map: &HashMap<&str, (&str, &str)>,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    control: &Control,
) -> CResult<ShigureHankelRealizationBody, E> {
    let mut inputs = BTreeMap::new();
    for (id, mat, sp) in &body.inputs {
        let Some(&sort) = sort_map.get(id.name.as_str()) else {
            return reference(
                id.span,
                format!("unknown sort `{}` in `input` of {label}", id.name),
            );
        };
        if inputs.contains_key(&id.name) {
            return duplicate(
                id.span,
                format!("duplicate `input` for sort `{}` in {label}", id.name),
            );
        }
        let checked = check_matrix_values(
            mat,
            sort.state_dim,
            sort.input_dim,
            coord_ctx,
            control,
            *sp,
            &format!("{label} `input` `{}`", id.name),
        )?;
        inputs.insert(id.name.clone(), checked);
    }
    for s_name in sort_map.keys() {
        if !inputs.contains_key(*s_name) {
            return p4_type_err(
                body.span,
                format!("{label} missing `input` matrix for sort `{s_name}`"),
            );
        }
    }

    let mut outputs = BTreeMap::new();
    for (id, mat, sp) in &body.outputs {
        let Some(&sort) = sort_map.get(id.name.as_str()) else {
            return reference(
                id.span,
                format!("unknown sort `{}` in `output` of {label}", id.name),
            );
        };
        if outputs.contains_key(&id.name) {
            return duplicate(
                id.span,
                format!("duplicate `output` for sort `{}` in {label}", id.name),
            );
        }
        let checked = check_matrix_values(
            mat,
            sort.output_dim,
            sort.state_dim,
            coord_ctx,
            control,
            *sp,
            &format!("{label} `output` `{}`", id.name),
        )?;
        outputs.insert(id.name.clone(), checked);
    }
    for s_name in sort_map.keys() {
        if !outputs.contains_key(*s_name) {
            return p4_type_err(
                body.span,
                format!("{label} missing `output` matrix for sort `{s_name}`"),
            );
        }
    }

    let mut op_matrices = BTreeMap::new();
    for (id, mat, sp) in &body.op_matrices {
        let Some(&(src_s, dst_s)) = op_map.get(id.name.as_str()) else {
            return reference(
                id.span,
                format!("unknown op `{}` in `op_matrix` of {label}", id.name),
            );
        };
        if op_matrices.contains_key(&id.name) {
            return duplicate(
                id.span,
                format!("duplicate `op_matrix` for op `{}` in {label}", id.name),
            );
        }
        let rows = sort_map[dst_s].state_dim;
        let cols = sort_map[src_s].state_dim;
        let checked = check_matrix_values(
            mat,
            rows,
            cols,
            coord_ctx,
            control,
            *sp,
            &format!("{label} `op_matrix` `{}`", id.name),
        )?;
        op_matrices.insert(id.name.clone(), checked);
    }
    for op_name in op_map.keys() {
        if !op_matrices.contains_key(*op_name) {
            return p4_type_err(
                body.span,
                format!("{label} missing `op_matrix` for op `{op_name}`"),
            );
        }
    }

    Ok(ShigureHankelRealizationBody {
        inputs,
        outputs,
        op_matrices,
        span: body.span,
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
            "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch23R {{\n  use vocabulary M version \"1\" digest \"{digest}\";\n  {body}\n}}"
        )
    }

    #[test]
    fn ch23_parses_valid_hankel_table_and_compare() {
        let (defs, digest) = sample_defs();
        let law = wrap(
            &digest,
            r#"
  shigure hankel_realization H1 {
    domain Q;
    origin static_analysis "src/mod.rs";
    sort S { state_dim 1; input_dim 1; output_dim 1; }
    op step : S -> S;
    law idem : io S -> S : [step, step] - [step] = 0;
    hankel_table {
      entry [] : S -> S = [[1]];
      entry [step] : S -> S = [[1]];
    }
    compare_realizations {
      left {
        input S = [[1]];
        output S = [[1]];
        op_matrix step = [[1]];
      }
      right {
        input S = [[2]];
        output S = [[rat(1, 2)]];
        op_matrix step = [[1]];
      }
    }
  }
"#,
        );
        let checked = check_law(law.as_bytes(), &defs).expect("valid ch23 hankel_realization");
        let task = &checked.shigure().hankel_realization_tasks["Ch23R.H1"];
        assert!(task.hankel_table.is_some());
        assert!(task.compare_realizations.is_some());
        assert_eq!(task.laws[0].terms.len(), 2);
    }

    #[test]
    fn ch23_rejects_duplicate_entry_bad_dim_bad_composition_zero_dim_and_injection() {
        let (defs, digest) = sample_defs();
        for (bad, expect_substr) in [
            (
                r#"shigure hankel_realization DupPath {
                    origin static_analysis "a.rs";
                    sort S { state_dim 1; input_dim 1; output_dim 1; }
                    hankel_table {
                      entry [] : S -> S = [[1]];
                      entry [] : S -> S = [[2]];
                    }
                }"#,
                "duplicate `hankel_table` entry",
            ),
            (
                r#"shigure hankel_realization BadDim {
                    origin static_analysis "a.rs";
                    sort S { state_dim 1; input_dim 1; output_dim 1; }
                    hankel_table {
                      entry [] : S -> S = [[1, 2]];
                    }
                }"#,
                "expected 1",
            ),
            (
                r#"shigure hankel_realization ZeroN {
                    origin static_analysis "a.rs";
                    sort S { state_dim 0; input_dim 1; output_dim 1; }
                    hankel_table {}
                }"#,
                "N >= 1",
            ),
            (
                r#"shigure hankel_realization BadOrder {
                    origin static_analysis "a.rs";
                    sort A { state_dim 1; input_dim 1; output_dim 1; }
                    sort B { state_dim 1; input_dim 1; output_dim 1; }
                    op f : A -> B;
                    op g : B -> A;
                    hankel_table {
                      entry [f, g] : A -> B = [[1]];
                    }
                }"#,
                "expects input sort `A`",
            ),
            (
                r#"shigure hankel_realization BadInj {
                    origin static_analysis "a.rs";
                    sort hankel_matrix { state_dim 1; input_dim 1; output_dim 1; }
                    hankel_table {}
                }"#,
                "conclusion injection",
            ),
            (
                r#"shigure hankel_realization BadZeroLawSort {
                    origin static_analysis "a.rs";
                    sort S { state_dim 1; input_dim 1; output_dim 1; }
                    law z0 : state MissingA -> MissingB : 0;
                    hankel_table { entry [] : S -> S = [[1]]; }
                }"#,
                "unknown source sort `MissingA`",
            ),
        ] {
            let err = check_law(wrap(&digest, bad).as_bytes(), &defs)
                .expect_err("invalid ch23 declaration must fail");
            assert!(
                format!("{err:?}").contains(expect_substr),
                "missing `{expect_substr}` in `{err:?}` for:\n{bad}"
            );
        }
    }
}
