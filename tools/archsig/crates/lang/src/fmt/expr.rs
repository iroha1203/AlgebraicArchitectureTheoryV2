//! 純粋式（`Expr`）およびパターン（`Pattern`）正規フォーマッタ。

use crate::ast::expr::{
    BinaryOp, Expr, ExprKind, Pattern, PatternKind, QuantDomain, QuantKind, UnaryOp,
};
use crate::fmt::{format_fp_lit, format_quoted, format_rat, format_type_expr, push_indent};
use std::fmt::Write;

/// 式を 1 行の標準形式で整形する（ブロック式 `match` のみ複数行）。
pub fn format_expr(expr: &Expr) -> String {
    let mut out = String::new();
    fmt_expr_prec(expr, 0, &mut out, 0);
    out
}

pub(crate) fn format_expr_at(expr: &Expr, indent: usize) -> String {
    let mut out = String::new();
    fmt_expr_prec(expr, 0, &mut out, indent);
    out
}

fn prec_of(expr: &Expr) -> u8 {
    match &expr.kind {
        ExprKind::Let { .. }
        | ExprKind::If { .. }
        | ExprKind::Match { .. }
        | ExprKind::Quant { .. } => 0,
        ExprKind::Binary { op, .. } => match op {
            BinaryOp::Implies => 1,
            BinaryOp::Or => 2,
            BinaryOp::And => 3,
            BinaryOp::Eq
            | BinaryOp::NotEq
            | BinaryOp::Lt
            | BinaryOp::LtEq
            | BinaryOp::Gt
            | BinaryOp::GtEq
            | BinaryOp::In => 4,
            BinaryOp::Add | BinaryOp::Sub => 5,
            BinaryOp::Mul => 6,
        },
        ExprKind::Pow { .. } => 7,
        ExprKind::Unary { .. } => 8,
        ExprKind::FieldAccess { .. }
        | ExprKind::TupleIndex { .. }
        | ExprKind::Call { .. }
        | ExprKind::Index { .. } => 9,
        _ => 10,
    }
}

fn fmt_expr_prec(expr: &Expr, min_prec: u8, out: &mut String, indent: usize) {
    archsig_common::maybe_grow_stack(|| fmt_expr_prec_inner(expr, min_prec, out, indent));
}

fn fmt_expr_prec_inner(expr: &Expr, min_prec: u8, out: &mut String, indent: usize) {
    let my_prec = prec_of(expr);
    let need_parens = my_prec < min_prec;
    if need_parens {
        out.push('(');
    }
    match &expr.kind {
        ExprKind::Unit => out.push_str("unit"),
        ExprKind::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        ExprKind::String(s) => out.push_str(&format_quoted(s)),
        ExprKind::Int(n) => out.push_str(&n.to_string()),
        ExprKind::Rat { num, den } => out.push_str(&format_rat(num, den)),
        ExprKind::Fp(fp) => out.push_str(&format_fp_lit(fp)),
        ExprKind::None => out.push_str("none"),
        ExprKind::Some(inner) => {
            out.push_str("some(");
            fmt_expr_prec(inner, 0, out, indent);
            out.push(')');
        }
        ExprKind::Var(name) => out.push_str(name),
        ExprKind::Ctor(tr) => out.push_str(&tr.joined()),
        ExprKind::QualDecl(dref) => out.push_str(&dref.joined()),
        ExprKind::Annotated { expr: inner, ty } => {
            out.push('(');
            fmt_expr_prec(inner, 0, out, indent);
            let _ = write!(out, " : {})", format_type_expr(ty));
        }
        ExprKind::Tuple(items) => {
            out.push('(');
            for (idx, it) in items.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                fmt_expr_prec(it, 0, out, indent);
            }
            out.push(')');
        }
        ExprKind::ListLit(items) => fmt_seq(items, '[', ']', out, indent),
        ExprKind::SetLit(items) => fmt_seq(items, '{', '}', out, indent),
        ExprKind::ListComp {
            elem,
            var,
            iter,
            filter,
        } => fmt_comp(
            CompFmt {
                elem,
                var,
                iter,
                filter: filter.as_deref(),
                open: '[',
                close: ']',
            },
            out,
            indent,
        ),
        ExprKind::SetComp {
            elem,
            var,
            iter,
            filter,
        } => fmt_comp(
            CompFmt {
                elem,
                var,
                iter,
                filter: filter.as_deref(),
                open: '{',
                close: '}',
            },
            out,
            indent,
        ),
        ExprKind::OwnedAll { target, owner } => {
            let _ = write!(out, "owned<{}>(", target.joined());
            fmt_expr_prec(owner, 0, out, indent);
            out.push(')');
        }
        ExprKind::Count(inner) => {
            out.push_str("count(");
            fmt_expr_prec(inner, 0, out, indent);
            out.push(')');
        }
        ExprKind::Sum(inner) => {
            out.push_str("sum(");
            fmt_expr_prec(inner, 0, out, indent);
            out.push(')');
        }
        ExprKind::Rem {
            expr: inner,
            modulus,
        } => {
            out.push_str("rem(");
            fmt_expr_prec(inner, 0, out, indent);
            let _ = write!(out, ", {modulus})");
        }
        ExprKind::FieldAccess {
            target,
            field,
            primed,
        } => {
            fmt_expr_prec(target, 9, out, indent);
            out.push('.');
            out.push_str(field);
            if *primed {
                out.push('\'');
            }
        }
        ExprKind::TupleIndex { target, index } => {
            if matches!(target.kind, ExprKind::TupleIndex { .. }) {
                out.push('(');
                fmt_expr_prec(target, 0, out, indent);
                out.push(')');
            } else {
                fmt_expr_prec(target, 9, out, indent);
            }
            let _ = write!(out, ".{index}");
        }
        ExprKind::Call { callee, args } => {
            fmt_expr_prec(callee, 9, out, indent);
            out.push('(');
            for (idx, a) in args.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                fmt_expr_prec(a, 0, out, indent);
            }
            out.push(')');
        }
        ExprKind::Index { target, index } => {
            fmt_expr_prec(target, 9, out, indent);
            out.push('[');
            fmt_expr_prec(index, 0, out, indent);
            out.push(']');
        }
        ExprKind::Pow { base, exp } => {
            fmt_expr_prec(base, 9, out, indent);
            let _ = write!(out, "^{exp}");
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnaryOp::Not => {
                out.push_str("not ");
                fmt_expr_prec(inner, 8, out, indent);
            }
            UnaryOp::Neg => {
                use num_traits::Zero;
                out.push('-');
                let needs_parens = matches!(
                    &inner.kind,
                    ExprKind::Fp(fp) if fp.value.is_zero()
                ) || matches!(
                    &inner.kind,
                    ExprKind::Int(n) if n.is_zero()
                ) || matches!(
                    &inner.kind,
                    ExprKind::Rat { num, .. } if num.is_zero()
                );
                if needs_parens {
                    out.push('(');
                    fmt_expr_prec(inner, 0, out, indent);
                    out.push(')');
                } else {
                    fmt_expr_prec(inner, 9, out, indent);
                }
            }
        },
        ExprKind::Binary { op, lhs, rhs } => {
            let (op_str, l_prec, r_prec) = match op {
                BinaryOp::Implies => ("implies", 2, 1),
                BinaryOp::Or => ("or", 2, 3),
                BinaryOp::And => ("and", 3, 4),
                BinaryOp::Eq => ("==", 5, 5),
                BinaryOp::NotEq => ("!=", 5, 5),
                BinaryOp::Lt => ("<", 5, 5),
                BinaryOp::LtEq => ("<=", 5, 5),
                BinaryOp::Gt => (">", 5, 5),
                BinaryOp::GtEq => (">=", 5, 5),
                BinaryOp::In => ("in", 5, 5),
                BinaryOp::Add => ("+", 5, 6),
                BinaryOp::Sub => ("-", 5, 6),
                BinaryOp::Mul => ("*", 6, 7),
            };
            fmt_expr_prec(lhs, l_prec, out, indent);
            let _ = write!(out, " {op_str} ");
            fmt_expr_prec(rhs, r_prec, out, indent);
        }
        ExprKind::Let { name, value, body } => {
            let _ = write!(out, "let {name} = ");
            if contains_bare_in(value) {
                out.push('(');
                fmt_expr_prec(value, 0, out, indent);
                out.push(')');
            } else {
                fmt_expr_prec(value, 0, out, indent);
            }
            out.push_str(" in ");
            fmt_expr_prec(body, 0, out, indent);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push_str("if ");
            fmt_expr_prec(cond, 0, out, indent);
            out.push_str(" then ");
            fmt_expr_prec(then_branch, 0, out, indent);
            out.push_str(" else ");
            fmt_expr_prec(else_branch, 0, out, indent);
        }
        ExprKind::Match { scrutinee, arms } => {
            out.push_str("match ");
            fmt_expr_prec(scrutinee, 1, out, indent);
            out.push_str(" {\n");
            for arm in arms {
                push_indent(out, indent + 1);
                format_pattern_into(&arm.pattern, out);
                out.push_str(" => ");
                fmt_expr_prec(&arm.body, 0, out, indent + 1);
                out.push_str(";\n");
            }
            push_indent(out, indent);
            out.push('}');
        }
        ExprKind::Quant {
            kind,
            var,
            domain,
            body,
        } => {
            let kw = match kind {
                QuantKind::Forall => "forall",
                QuantKind::Exists => "exists",
            };
            let _ = write!(out, "{kw} {var}");
            match domain {
                QuantDomain::Collection(col) => {
                    out.push_str(" in ");
                    fmt_expr_prec(col, 1, out, indent);
                }
                QuantDomain::Type(ty) => {
                    let _ = write!(out, ": {}", format_type_expr(ty));
                }
            }
            out.push_str(". ");
            fmt_expr_prec(body, 0, out, indent);
        }
    }
    if need_parens {
        out.push(')');
    }
}

fn contains_bare_in(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Binary {
            op: BinaryOp::In, ..
        } => true,
        ExprKind::Binary { lhs, rhs, .. } => contains_bare_in(lhs) || contains_bare_in(rhs),
        ExprKind::Let { body, .. } => contains_bare_in(body),
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            contains_bare_in(cond) || contains_bare_in(then_branch) || contains_bare_in(else_branch)
        }
        ExprKind::Match { scrutinee, .. } => contains_bare_in(scrutinee),
        ExprKind::Quant { domain, body, .. } => {
            matches!(domain, QuantDomain::Collection(col) if contains_bare_in(col))
                || contains_bare_in(body)
        }
        _ => false,
    }
}

fn fmt_seq(items: &[Expr], open: char, close: char, out: &mut String, indent: usize) {
    out.push(open);
    for (idx, it) in items.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        fmt_expr_prec(it, 0, out, indent);
    }
    out.push(close);
}

struct CompFmt<'a> {
    elem: &'a Expr,
    var: &'a str,
    iter: &'a Expr,
    filter: Option<&'a Expr>,
    open: char,
    close: char,
}

fn fmt_comp(comp: CompFmt<'_>, out: &mut String, indent: usize) {
    out.push(comp.open);
    fmt_expr_prec(comp.elem, 0, out, indent);
    let _ = write!(out, " | {} in ", comp.var);
    fmt_expr_prec(comp.iter, 0, out, indent);
    if let Some(f) = comp.filter {
        out.push_str(" where ");
        fmt_expr_prec(f, 0, out, indent);
    }
    out.push(comp.close);
}

fn format_pattern_into(pat: &Pattern, out: &mut String) {
    match &pat.kind {
        PatternKind::Wildcard => out.push('_'),
        PatternKind::Unit => out.push_str("unit"),
        PatternKind::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        PatternKind::String(s) => out.push_str(&format_quoted(s)),
        PatternKind::Int(n) => out.push_str(&n.to_string()),
        PatternKind::Rat { num, den } => out.push_str(&format_rat(num, den)),
        PatternKind::Fp(fp) => out.push_str(&format_fp_lit(fp)),
        PatternKind::None => out.push_str("none"),
        PatternKind::Some(inner) => {
            out.push_str("some(");
            format_pattern_into(inner, out);
            out.push(')');
        }
        PatternKind::Tuple(items) => {
            out.push('(');
            for (idx, it) in items.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                format_pattern_into(it, out);
            }
            out.push(')');
        }
        PatternKind::Ctor { path, args } => {
            out.push_str(&path.joined());
            if !args.is_empty() {
                out.push('(');
                for (idx, a) in args.iter().enumerate() {
                    if idx > 0 {
                        out.push_str(", ");
                    }
                    format_pattern_into(a, out);
                }
                out.push(')');
            }
        }
        PatternKind::Var(v) => out.push_str(v),
    }
}
