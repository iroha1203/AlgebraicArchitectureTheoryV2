//! 統一 Law DSL（`*.law`）正規フォーマッタ。

use crate::ast::law::{
    ChangeClause, ChangeDecl, CorrClause, CorrespondenceDecl, ExposeClause, ExposeDecl, FixTarget,
    InvariantDecl, InvariantRole, LawDecl, LawFile, LawModule, MigrationClause, MigrationDecl,
    OperationDecl, ViewDecl, WordStep,
};
use crate::fmt::expr::format_expr_at;
use crate::fmt::{format_params, format_rat_or_int, format_type_expr, push_doc_comments};
use std::fmt::Write;

pub fn format_law_file(file: &LawFile) -> String {
    let mut out = String::new();
    for (idx, m) in file.modules.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        format_law_module(&mut out, m);
    }
    out
}

fn format_law_module(out: &mut String, m: &LawModule) {
    push_doc_comments(out, &m.doc_comments, 0);
    let _ = writeln!(
        out,
        "law {} using {} {{",
        m.name,
        m.using_schemas.join(", ")
    );
    for u in &m.uses {
        match &u.alias {
            Some(a) => {
                let _ = writeln!(out, "  use {} as {a};", u.target);
            }
            None => {
                let _ = writeln!(out, "  use {};", u.target);
            }
        }
    }
    if !m.uses.is_empty() && !m.decls.is_empty() {
        out.push('\n');
    }
    for (idx, decl) in m.decls.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        match decl {
            LawDecl::View(v) => format_view(out, v),
            LawDecl::Expose(ex) => format_expose(out, ex),
            LawDecl::Invariant(inv) => format_invariant(out, inv),
            LawDecl::Operation(op) => format_operation(out, op),
            LawDecl::Change(ch) => format_change(out, ch),
            LawDecl::Correspondence(corr) => format_correspondence(out, corr),
            LawDecl::Migration(mig) => format_migration(out, mig),
        }
    }
    out.push_str("}\n");
}

fn opt_paren_params(params: &[crate::ast::types::Param]) -> String {
    if params.is_empty() {
        String::new()
    } else {
        format!("({})", format_params(params))
    }
}

fn format_view(out: &mut String, v: &ViewDecl) {
    push_doc_comments(out, &v.doc_comments, 1);
    let _ = write!(
        out,
        "  view {}{}: {}",
        v.name,
        opt_paren_params(&v.params),
        format_type_expr(&v.ret_ty)
    );
    if let Some(cost) = &v.observe_cost {
        let _ = write!(out, " observe_cost {}", format_rat_or_int(cost));
    }
    let _ = writeln!(out, " = {};", format_expr_at(&v.body, 1));
}

fn format_expose(out: &mut String, ex: &ExposeDecl) {
    push_doc_comments(out, &ex.doc_comments, 1);
    let _ = write!(out, "  expose {}{}", ex.name, opt_paren_params(&ex.params));
    if let Some(w) = &ex.when_expr {
        let _ = write!(out, " when {}", format_expr_at(w, 1));
    }
    out.push_str(" {\n");
    for clause in &ex.clauses {
        match clause {
            ExposeClause::Reads { exprs, .. } => {
                let parts: Vec<String> = exprs.iter().map(|e| format_expr_at(e, 2)).collect();
                let _ = writeln!(out, "    reads {};", parts.join(", "));
            }
            ExposeClause::OptionalReads { expr, cost, .. } => {
                let _ = write!(out, "    optional_reads {}", format_expr_at(expr, 2));
                if let Some(c) = cost {
                    let _ = write!(out, " cost {}", format_rat_or_int(c));
                }
                out.push_str(";\n");
            }
            ExposeClause::ObserveCost { expr, cost, .. } => {
                let _ = writeln!(
                    out,
                    "    observe_cost {} = {};",
                    format_expr_at(expr, 2),
                    format_rat_or_int(cost)
                );
            }
        }
    }
    out.push_str("  }\n");
}

fn format_invariant(out: &mut String, inv: &InvariantDecl) {
    push_doc_comments(out, &inv.doc_comments, 1);
    let role = match inv.role {
        InvariantRole::Required => "required",
        InvariantRole::Optional => "optional",
    };
    let _ = write!(
        out,
        "  invariant {role} {}{}",
        inv.name,
        opt_paren_params(&inv.params)
    );
    if let Some(w) = &inv.when_expr {
        let _ = write!(out, " when {}", format_expr_at(w, 1));
    }
    let _ = writeln!(out, " {{\n    {}\n  }}", format_expr_at(&inv.body, 2));
}

fn format_operation(out: &mut String, op: &OperationDecl) {
    push_doc_comments(out, &op.doc_comments, 1);
    let _ = write!(
        out,
        "  operation {}{}",
        op.name,
        opt_paren_params(&op.params)
    );
    if let Some(w) = &op.when_expr {
        let _ = write!(out, " when {}", format_expr_at(w, 1));
    }
    out.push_str(" {\n");
    for pa in &op.post_assigns {
        let _ = writeln!(
            out,
            "    {}.{}' = {};",
            pa.target,
            pa.field,
            format_expr_at(&pa.value, 2)
        );
    }
    out.push_str("  }\n");
}

fn format_change(out: &mut String, ch: &ChangeDecl) {
    push_doc_comments(out, &ch.doc_comments, 1);
    let _ = write!(out, "  change {}{}", ch.name, opt_paren_params(&ch.params));
    if let Some(w) = &ch.when_expr {
        let _ = write!(out, " when {}", format_expr_at(w, 1));
    }
    if let Some(c) = &ch.default_cost {
        let _ = write!(out, " cost {}", format_rat_or_int(c));
    }
    out.push_str(" {\n");
    for clause in &ch.clauses {
        match clause {
            ChangeClause::Fix { target, .. } => match target {
                FixTarget::Decl(d) => {
                    let _ = writeln!(out, "    fix {};", d.joined());
                }
                FixTarget::Field { target, field } => {
                    let _ = writeln!(out, "    fix {target}.{field};");
                }
            },
            ChangeClause::Allow {
                target,
                field,
                value,
                cost,
                ..
            } => {
                let _ = write!(
                    out,
                    "    allow {target}.{field} = {}",
                    format_expr_at(value, 2)
                );
                if let Some(c) = cost {
                    let _ = write!(out, " cost {}", format_rat_or_int(c));
                }
                out.push_str(";\n");
            }
            ChangeClause::ObserveCost { expr, cost, .. } => {
                let _ = writeln!(
                    out,
                    "    observe_cost {} = {};",
                    format_expr_at(expr, 2),
                    format_rat_or_int(cost)
                );
            }
            ChangeClause::Goal { expr, .. } => {
                let _ = writeln!(out, "    goal {};", format_expr_at(expr, 2));
            }
            ChangeClause::Invertible { expr, .. } => {
                let _ = writeln!(out, "    invertible {};", format_expr_at(expr, 2));
            }
        }
    }
    out.push_str("  }\n");
}

fn format_correspondence(out: &mut String, corr: &CorrespondenceDecl) {
    push_doc_comments(out, &corr.doc_comments, 1);
    let _ = writeln!(
        out,
        "  correspondence {}({} -> {}) {{",
        corr.name,
        format_params(&corr.left_params),
        format_params(&corr.right_params)
    );
    for clause in &corr.clauses {
        match clause {
            CorrClause::Map { left, right, .. } => {
                let _ = writeln!(
                    out,
                    "    map {} -> {};",
                    format_expr_at(left, 2),
                    format_expr_at(right, 2)
                );
            }
            CorrClause::Lift {
                target,
                field,
                expr,
                ..
            } => {
                let _ = writeln!(
                    out,
                    "    lift {target}.{field} = {};",
                    format_expr_at(expr, 2)
                );
            }
            CorrClause::Domain { expr, .. } => {
                let _ = writeln!(out, "    domain {};", format_expr_at(expr, 2));
            }
            CorrClause::Preserve { target, .. } => {
                let _ = writeln!(out, "    preserve {};", target.joined());
            }
            CorrClause::Translate {
                from_op, to_ops, ..
            } => {
                let _ = writeln!(out, "    translate {from_op} -> [{}];", to_ops.join(", "));
            }
            CorrClause::CheckWord {
                name,
                params,
                steps,
                ..
            } => {
                let _ = writeln!(
                    out,
                    "    check_word {}{} {};",
                    name,
                    opt_paren_params(params),
                    format_word_steps(steps)
                );
            }
            CorrClause::LiftWord {
                name,
                params,
                steps,
                max_length,
                ..
            } => {
                let _ = write!(
                    out,
                    "    lift_word {}{} {}",
                    name,
                    opt_paren_params(params),
                    format_word_steps(steps)
                );
                if let Some(m) = max_length {
                    let _ = write!(out, " max_length {m}");
                }
                out.push_str(";\n");
            }
            CorrClause::Symmetry { name, rules, .. } => {
                let _ = writeln!(out, "    symmetry {name} {{");
                for r in rules {
                    let _ = writeln!(out, "      {} -> {};", r.lhs, r.rhs);
                }
                out.push_str("    }\n");
            }
            CorrClause::Transition { name, .. } => {
                let _ = writeln!(out, "    transition {name};");
            }
            CorrClause::AllowSymmetry { names, .. } => {
                let _ = writeln!(out, "    allow_symmetry [{}];", names.join(", "));
            }
        }
    }
    out.push_str("  }\n");
}

fn format_word_steps(steps: &[WordStep]) -> String {
    let parts: Vec<String> = steps
        .iter()
        .map(|s| {
            if s.args.is_empty() {
                s.op.clone()
            } else {
                let args: Vec<String> = s.args.iter().map(|a| format_expr_at(a, 2)).collect();
                format!("{}({})", s.op, args.join(", "))
            }
        })
        .collect();
    format!("[{}]", parts.join(", "))
}

fn format_migration(out: &mut String, mig: &MigrationDecl) {
    push_doc_comments(out, &mig.doc_comments, 1);
    let _ = writeln!(
        out,
        "  migration {}{} {{",
        mig.name,
        opt_paren_params(&mig.params)
    );
    for clause in &mig.clauses {
        match clause {
            MigrationClause::MaxConcurrentChanges { value, .. } => {
                let _ = writeln!(out, "    max_concurrent_changes {value};");
            }
            MigrationClause::MaxTemporaryBridges { value, .. } => {
                let _ = writeln!(out, "    max_temporary_bridges {value};");
            }
            MigrationClause::MaxSteps { value, .. } => {
                let _ = writeln!(out, "    max_steps {value};");
            }
            MigrationClause::Bridge {
                id, left, right, ..
            } => {
                let _ = writeln!(out, "    bridge {id} between {left} and {right};");
            }
            MigrationClause::Phase {
                id,
                resource,
                when_expr,
                ..
            } => {
                let _ = write!(out, "    phase {id}");
                if let Some(r) = resource {
                    let _ = write!(out, " resource {r}");
                }
                if let Some(w) = when_expr {
                    let _ = write!(out, " when {}", format_expr_at(w, 2));
                }
                out.push_str(";\n");
            }
            MigrationClause::Step {
                id,
                from_phase,
                to_phase,
                via,
                changes,
                cost,
                width,
                after,
                ..
            } => {
                let _ = write!(out, "    step {id}");
                if let (Some(fp), Some(tp)) = (from_phase, to_phase) {
                    let _ = write!(out, " from {fp} to {tp}");
                }
                if let Some(v) = via {
                    let _ = write!(out, " via {}", v.joined());
                }
                let chs: Vec<String> = changes
                    .iter()
                    .map(|c| format!("{}.{}", c.target, c.field))
                    .collect();
                let _ = write!(out, " changes [{}]", chs.join(", "));
                if let Some(c) = cost {
                    let _ = write!(out, " cost {}", format_rat_or_int(c));
                }
                if let Some(w) = width {
                    let _ = write!(out, " width {w}");
                }
                if !after.is_empty() {
                    let _ = write!(out, " after {}", after.join(", "));
                }
                out.push_str(";\n");
            }
        }
    }
    out.push_str("  }\n");
}
