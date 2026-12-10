//! 型付きコア式 IR 構造・節 IR・共通走査/分類/正規整形ヘルパ。

use crate::model::{IrRat, IrView};
pub use archsig_lang::ast::archmap::{OriginKind, OriginMode};
pub use archsig_lang::ast::expr::{BinaryOp, QuantKind, UnaryOp};
pub use archsig_lang::ast::law::InvariantRole;
use archsig_lang::check::schema::ResolvedType;
pub use archsig_lang::typed::{
    TypedExpr, TypedExprKind, TypedMatchArm, TypedPattern, TypedPatternKind, TypedQuantDomain,
};
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use std::collections::{BTreeMap, BTreeSet, HashSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrPostAssign {
    pub target: String,
    pub owner_type_qname: String,
    pub field: String,
    pub value: TypedExpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IrExposeClause {
    Reads(Vec<TypedExpr>),
    OptionalReads {
        expr: TypedExpr,
        cost: Option<IrRat>,
    },
    ObserveCost {
        expr: TypedExpr,
        cost: IrRat,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IrChangeClause {
    FixDecl(String),
    FixField {
        target: String,
        owner_type_qname: String,
        field: String,
    },
    Allow {
        target: String,
        owner_type_qname: String,
        field: String,
        value: TypedExpr,
        cost: Option<IrRat>,
    },
    ObserveCost {
        expr: TypedExpr,
        cost: IrRat,
    },
    Goal(TypedExpr),
    Invertible(TypedExpr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrWordStep {
    pub op: String,
    pub args: Vec<TypedExpr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrSymRule {
    pub lhs: String,
    pub rhs: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IrCorrClause {
    Map {
        left: TypedExpr,
        right: TypedExpr,
    },
    Lift {
        target: String,
        owner_type_qname: String,
        field: String,
        expr: TypedExpr,
    },
    Domain(TypedExpr),
    Preserve(String),
    Translate {
        from_op: String,
        to_ops: Vec<String>,
    },
    CheckWord {
        name: String,
        params: Vec<(String, ResolvedType)>,
        steps: Vec<IrWordStep>,
    },
    LiftWord {
        name: String,
        params: Vec<(String, ResolvedType)>,
        steps: Vec<IrWordStep>,
        max_length: Option<u64>,
    },
    Symmetry {
        name: String,
        rules: Vec<IrSymRule>,
    },
    Transition {
        name: String,
    },
    AllowSymmetry {
        names: Vec<String>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IrMigrationClause {
    MaxConcurrentChanges(u64),
    MaxTemporaryBridges(u64),
    MaxSteps(u64),
    Bridge {
        id: String,
        left: String,
        right: String,
    },
    Phase {
        id: String,
        resource: Option<u64>,
        when_expr: Option<TypedExpr>,
    },
    Step {
        id: String,
        from_phase: Option<String>,
        to_phase: Option<String>,
        via: Option<String>,
        changes: Vec<(String, String, String)>,
        cost: Option<IrRat>,
        width: Option<u64>,
        after: Vec<String>,
    },
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CoeffDomainStats {
    pub has_typed_z: bool,
    pub has_int_lit: bool,
    pub has_q: bool,
    pub fp_moduli: BTreeSet<BigUint>,
}

impl CoeffDomainStats {
    pub fn record_ty(&mut self, ty: &ResolvedType) {
        match ty {
            ResolvedType::Z => self.has_typed_z = true,
            ResolvedType::Q => self.has_q = true,
            ResolvedType::Fp(p) => {
                self.fp_moduli.insert(p.clone());
            }
            _ => {}
        }
    }

    pub fn merge(&mut self, other: &Self) {
        self.has_typed_z |= other.has_typed_z;
        self.has_int_lit |= other.has_int_lit;
        self.has_q |= other.has_q;
        self.fp_moduli.extend(other.fp_moduli.iter().cloned());
    }

    pub fn effective_has_z(&self) -> bool {
        self.has_typed_z || (self.has_int_lit && !self.has_q && self.fp_moduli.is_empty())
    }
}

/// `TypedExpr` 内の全ノードを先順で走査する共通トラバーサ（直接式のみ、`ViewCall` 先は展開しない）。
pub fn visit_typed_expr(expr: &TypedExpr, on_node: &mut impl FnMut(&TypedExpr)) {
    on_node(expr);
    match &expr.kind {
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None
        | TypedExprKind::Var(_) => {}
        TypedExprKind::Some(inner)
        | TypedExprKind::OwnedAll { owner: inner, .. }
        | TypedExprKind::Count(inner)
        | TypedExprKind::Sum(inner)
        | TypedExprKind::Rem { expr: inner, .. }
        | TypedExprKind::FieldAccess { target: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. }
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. } => visit_typed_expr(inner, on_node),
        TypedExprKind::ViewCall { args, .. } | TypedExprKind::Ctor { args, .. } => {
            for a in args {
                visit_typed_expr(a, on_node);
            }
        }
        TypedExprKind::FnCall { callee, args } => {
            visit_typed_expr(callee, on_node);
            for a in args {
                visit_typed_expr(a, on_node);
            }
        }
        TypedExprKind::Tuple(items)
        | TypedExprKind::ListLit(items)
        | TypedExprKind::SetLit(items) => {
            for it in items {
                visit_typed_expr(it, on_node);
            }
        }
        TypedExprKind::ListComp {
            elem, iter, filter, ..
        }
        | TypedExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            visit_typed_expr(iter, on_node);
            if let Some(f) = filter {
                visit_typed_expr(f, on_node);
            }
            visit_typed_expr(elem, on_node);
        }
        TypedExprKind::Index { target, index } => {
            visit_typed_expr(target, on_node);
            visit_typed_expr(index, on_node);
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            visit_typed_expr(lhs, on_node);
            visit_typed_expr(rhs, on_node);
        }
        TypedExprKind::Let { value, body, .. } => {
            visit_typed_expr(value, on_node);
            visit_typed_expr(body, on_node);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            visit_typed_expr(cond, on_node);
            visit_typed_expr(then_branch, on_node);
            visit_typed_expr(else_branch, on_node);
        }
        TypedExprKind::Match { scrutinee, arms } => {
            visit_typed_expr(scrutinee, on_node);
            for arm in arms {
                visit_typed_expr(&arm.body, on_node);
            }
        }
        TypedExprKind::Quant { domain, body, .. } => {
            if let TypedQuantDomain::Collection(col) = domain {
                visit_typed_expr(col, on_node);
            }
            visit_typed_expr(body, on_node);
        }
    }
}

/// `TypedExpr`（および到達する `IrView` 本文）から数値係数域統計を収集する共通ヘルパ。
pub fn collect_typed_coeff_stats(
    expr: &TypedExpr,
    views: &BTreeMap<String, IrView>,
    out: &mut CoeffDomainStats,
    visited_views: &mut HashSet<String>,
) {
    let mut called_views = Vec::new();
    visit_typed_expr(expr, &mut |node| {
        out.record_ty(&node.ty);
        match &node.kind {
            TypedExprKind::Int(_) => out.has_int_lit = true,
            TypedExprKind::Rat { .. } => out.has_q = true,
            TypedExprKind::Fp { modulus, .. } => {
                out.fp_moduli.insert(modulus.clone());
            }
            TypedExprKind::ViewCall { view_qname, .. } => {
                called_views.push(view_qname.clone());
            }
            TypedExprKind::Quant {
                var_ty,
                domain: TypedQuantDomain::Type(ty),
                ..
            } => {
                out.record_ty(var_ty);
                out.record_ty(ty);
            }
            _ => {}
        }
    });
    for vq in called_views {
        if visited_views.insert(vq.clone())
            && let Some(v) = views.get(&vq)
        {
            collect_typed_coeff_stats(&v.body, views, out, visited_views);
        }
    }
}

/// `ResolvedType` の正規 DSL 表記を返す（Rust `Debug` 書式非依存）。
pub fn format_resolved_type(ty: &ResolvedType) -> String {
    match ty {
        ResolvedType::Unit => "Unit".to_owned(),
        ResolvedType::Bool => "Bool".to_owned(),
        ResolvedType::Text => "Text".to_owned(),
        ResolvedType::Z => "Z".to_owned(),
        ResolvedType::Q => "Q".to_owned(),
        ResolvedType::Fp(p) => format!("Fp({p})"),
        ResolvedType::Ref(q) => format!("Ref<{q}>"),
        ResolvedType::Owned { target, owner } => format!("Owned<{target},{owner}>"),
        ResolvedType::Tuple(ts) => {
            let ss: Vec<String> = ts.iter().map(format_resolved_type).collect();
            format!("({})", ss.join(","))
        }
        ResolvedType::List(t) => format!("List<{}>", format_resolved_type(t)),
        ResolvedType::Set(t) => format!("Set<{}>", format_resolved_type(t)),
        ResolvedType::Option(t) => format!("Option<{}>", format_resolved_type(t)),
        ResolvedType::Map(k, v) => {
            format!(
                "Map<{},{}>",
                format_resolved_type(k),
                format_resolved_type(v)
            )
        }
        ResolvedType::Fn { params, ret } => {
            let ps: Vec<String> = params.iter().map(format_resolved_type).collect();
            format!("Fn({})->{}", ps.join(","), format_resolved_type(ret))
        }
        ResolvedType::Data(q) => format!("Data({q})"),
        ResolvedType::Entity(q) => format!("Entity({q})"),
        ResolvedType::Arrow(q) => format!("Arrow({q})"),
    }
}

/// 文字列リテラルを決定論的にエスケープしてフォーマットする（Rust `Debug` 非依存）。
pub fn escape_canonical_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                use std::fmt::Write;
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `TypedExpr` の決定論的・スパン非依存文字列表現（`ir_digest` 等向け）。
pub fn format_typed_expr(expr: &TypedExpr) -> String {
    let body = match &expr.kind {
        TypedExprKind::Unit => "()".to_owned(),
        TypedExprKind::Bool(b) => b.to_string(),
        TypedExprKind::String(s) => escape_canonical_str(s),
        TypedExprKind::Int(n) => n.to_string(),
        TypedExprKind::Rat { num, den } => IrRat::try_new(num.clone(), den.clone())
            .map_or_else(|| format!("{num}/{den}"), |r| r.to_display_string()),
        TypedExprKind::Fp { value, modulus } => format_fp_canonical(value, modulus),
        TypedExprKind::None => "none".to_owned(),
        TypedExprKind::Some(inner) => format!("some({})", format_typed_expr(inner)),
        TypedExprKind::Var(name) => name.clone(),
        TypedExprKind::ViewCall { view_qname, args } => {
            if args.is_empty() {
                format!("view:{view_qname}()")
            } else {
                let ss: Vec<String> = args.iter().map(format_typed_expr).collect();
                format!("view:{view_qname}({})", ss.join(","))
            }
        }
        TypedExprKind::Ctor {
            ctor_qname, args, ..
        } => {
            if args.is_empty() {
                format!("ctor:{ctor_qname}")
            } else {
                let ss: Vec<String> = args.iter().map(format_typed_expr).collect();
                format!("ctor:{ctor_qname}({})", ss.join(","))
            }
        }
        TypedExprKind::FnCall { callee, args } => {
            let ss: Vec<String> = args.iter().map(format_typed_expr).collect();
            format!("{}({})", format_typed_expr(callee), ss.join(","))
        }
        TypedExprKind::Tuple(items) => {
            let ss: Vec<String> = items.iter().map(format_typed_expr).collect();
            format!("({})", ss.join(","))
        }
        TypedExprKind::ListLit(items) => {
            let ss: Vec<String> = items.iter().map(format_typed_expr).collect();
            format!("[{}]", ss.join(","))
        }
        TypedExprKind::SetLit(items) => {
            let ss: Vec<String> = items.iter().map(format_typed_expr).collect();
            format!("{{{}}}", ss.join(","))
        }
        TypedExprKind::ListComp {
            elem,
            var,
            iter,
            filter,
            ..
        } => {
            let flt = filter
                .as_deref()
                .map_or_else(String::new, |f| format!(" where {}", format_typed_expr(f)));
            format!(
                "[{} | {var} in {}{flt}]",
                format_typed_expr(elem),
                format_typed_expr(iter)
            )
        }
        TypedExprKind::SetComp {
            elem,
            var,
            iter,
            filter,
            ..
        } => {
            let flt = filter
                .as_deref()
                .map_or_else(String::new, |f| format!(" where {}", format_typed_expr(f)));
            format!(
                "{{{} | {var} in {}{flt}}}",
                format_typed_expr(elem),
                format_typed_expr(iter)
            )
        }
        TypedExprKind::OwnedAll {
            target_qname,
            owner,
        } => format!("owned<{target_qname}>({})", format_typed_expr(owner)),
        TypedExprKind::Count(inner) => format!("count({})", format_typed_expr(inner)),
        TypedExprKind::Sum(inner) => format!("sum({})", format_typed_expr(inner)),
        TypedExprKind::Rem { expr, modulus } => {
            format!("rem({},{modulus})", format_typed_expr(expr))
        }
        TypedExprKind::FieldAccess {
            target,
            owner_type_qname,
            field,
            primed,
        } => {
            let tick = if *primed { "'" } else { "" };
            format!(
                "({}@{owner_type_qname}).{field}{tick}",
                format_typed_expr(target)
            )
        }
        TypedExprKind::TupleIndex { target, index } => {
            format!("{}.{index}", format_typed_expr(target))
        }
        TypedExprKind::Index { target, index } => {
            format!(
                "{}[{}]",
                format_typed_expr(target),
                format_typed_expr(index)
            )
        }
        TypedExprKind::Pow { base, exp } => format!("({}^{exp})", format_typed_expr(base)),
        TypedExprKind::Unary { op, expr } => {
            let sym = match op {
                UnaryOp::Not => "not ",
                UnaryOp::Neg => "-",
            };
            format!("({sym}{})", format_typed_expr(expr))
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            let sym = match op {
                BinaryOp::Implies => "==>",
                BinaryOp::Or => "or",
                BinaryOp::And => "and",
                BinaryOp::Eq => "==",
                BinaryOp::NotEq => "!=",
                BinaryOp::Lt => "<",
                BinaryOp::LtEq => "<=",
                BinaryOp::Gt => ">",
                BinaryOp::GtEq => ">=",
                BinaryOp::In => "in",
                BinaryOp::Add => "+",
                BinaryOp::Sub => "-",
                BinaryOp::Mul => "*",
            };
            format!(
                "({} {sym} {})",
                format_typed_expr(lhs),
                format_typed_expr(rhs)
            )
        }
        TypedExprKind::Let { name, value, body } => {
            format!(
                "(let {name}={} in {})",
                format_typed_expr(value),
                format_typed_expr(body)
            )
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => format!(
            "(if {} then {} else {})",
            format_typed_expr(cond),
            format_typed_expr(then_branch),
            format_typed_expr(else_branch)
        ),
        TypedExprKind::Match { scrutinee, arms } => {
            let arm_ss: Vec<String> = arms
                .iter()
                .map(|a| {
                    format!(
                        "{}=>{}",
                        format_typed_pattern(&a.pattern),
                        format_typed_expr(&a.body)
                    )
                })
                .collect();
            format!(
                "match {} {{{}}}",
                format_typed_expr(scrutinee),
                arm_ss.join(";")
            )
        }
        TypedExprKind::Quant {
            kind,
            var,
            domain,
            body,
            ..
        } => {
            let qk = match kind {
                QuantKind::Forall => "forall",
                QuantKind::Exists => "exists",
            };
            let dom = match domain {
                TypedQuantDomain::Collection(e) => format_typed_expr(e),
                TypedQuantDomain::Type(t) => format_resolved_type(t),
            };
            format!("({qk} {var} in {dom}. {})", format_typed_expr(body))
        }
    };
    format!("({body}:{})", format_resolved_type(&expr.ty))
}

fn format_fp_canonical(value: &BigInt, modulus: &BigUint) -> String {
    let m = BigInt::from(modulus.clone());
    let norm = value.mod_floor(&m);
    format!("({norm} mod {modulus})")
}

fn format_typed_pattern(pat: &TypedPattern) -> String {
    match &pat.kind {
        TypedPatternKind::Wildcard => "_".to_owned(),
        TypedPatternKind::Unit => "()".to_owned(),
        TypedPatternKind::Bool(b) => b.to_string(),
        TypedPatternKind::String(s) => escape_canonical_str(s),
        TypedPatternKind::Int(n) => n.to_string(),
        TypedPatternKind::Rat { num, den } => IrRat::try_new(num.clone(), den.clone())
            .map_or_else(|| format!("{num}/{den}"), |r| r.to_display_string()),
        TypedPatternKind::Fp { value, modulus } => format_fp_canonical(value, modulus),
        TypedPatternKind::None => "none".to_owned(),
        TypedPatternKind::Some(inner) => format!("some({})", format_typed_pattern(inner)),
        TypedPatternKind::Tuple(items) => {
            let ss: Vec<String> = items.iter().map(format_typed_pattern).collect();
            format!("({})", ss.join(","))
        }
        TypedPatternKind::Ctor {
            ctor_qname, args, ..
        } => {
            if args.is_empty() {
                ctor_qname.clone()
            } else {
                let ss: Vec<String> = args.iter().map(format_typed_pattern).collect();
                format!("{ctor_qname}({})", ss.join(","))
            }
        }
        TypedPatternKind::Var(v) => v.clone(),
    }
}
