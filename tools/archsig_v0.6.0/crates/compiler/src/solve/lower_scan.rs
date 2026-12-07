//! `when` ガードおよび式内の可変スロット・探索変数依存走査（`view` / `Let` / `Quant` 再帰展開付き）。

use crate::solve::lower_expr::entity_or_arrow_qname;
use archsig_ir::{TypedExpr, TypedExprKind, TypedQuantDomain, UnifiedIr};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct MutableScanCtx<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) module_name: &'a str,
    pub(crate) using_schemas: &'a [String],
    pub(crate) entity_params: &'a [(String, ResolvedType)],
    pub(crate) search_vars: &'a [String],
    pub(crate) mutable_type_fields: &'a BTreeSet<(String, String)>,
}

struct ScanEnv<'a> {
    ir: &'a UnifiedIr,
    mutable_type_fields: &'a BTreeSet<(String, String)>,
}

pub(crate) fn expr_touches_mutable_or_search(
    expr: &TypedExpr,
    ctx: &MutableScanCtx<'_>,
) -> bool {
    let _ = (ctx.module_name, ctx.using_schemas);
    let mut param_types = BTreeMap::new();
    for (pname, pty) in ctx.entity_params {
        if let Some(tq) = entity_or_arrow_qname(pty) {
            param_types.insert(pname.as_str(), tq);
        }
    }
    let search_set: BTreeSet<&str> = ctx.search_vars.iter().map(String::as_str).collect();
    let senv = ScanEnv {
        ir: ctx.ir,
        mutable_type_fields: ctx.mutable_type_fields,
    };
    scan_expr_mutable(expr, &senv, &param_types, &search_set, 0)
}

fn scan_expr_mutable(
    expr: &TypedExpr,
    senv: &ScanEnv<'_>,
    param_types: &BTreeMap<&str, &str>,
    search_set: &BTreeSet<&str>,
    depth: usize,
) -> bool {
    if depth > 64 {
        return true;
    }
    match &expr.kind {
        TypedExprKind::Var(name) => search_set.contains(name.as_str()),
        TypedExprKind::ViewCall { view_qname, args } => {
            if args
                .iter()
                .any(|a| scan_expr_mutable(a, senv, param_types, search_set, depth))
            {
                return true;
            }
            let Some(v) = senv.ir.visibility_cover.views.get(view_qname) else {
                return true;
            };
            let mut sub_pt = BTreeMap::new();
            for ((vp, vty), arg) in v.params.iter().zip(args) {
                if let Some(tq) = entity_or_arrow_qname(vty) {
                    sub_pt.insert(vp.as_str(), tq);
                } else if let TypedExprKind::Var(orig) = &arg.kind
                    && let Some(&tq) = param_types.get(orig.as_str())
                {
                    sub_pt.insert(vp.as_str(), tq);
                }
            }
            let empty_sv = BTreeSet::new();
            scan_expr_mutable(&v.body, senv, &sub_pt, &empty_sv, depth + 1)
        }
        TypedExprKind::FieldAccess {
            target,
            owner_type_qname,
            field,
            ..
        } => {
            let tq = if let TypedExprKind::Var(pname) = &target.kind
                && let Some(&ptq) = param_types.get(pname.as_str())
            {
                ptq
            } else {
                owner_type_qname.as_str()
            };
            if !tq.is_empty()
                && senv
                    .mutable_type_fields
                    .contains(&(tq.to_owned(), field.clone()))
            {
                return true;
            }
            scan_expr_mutable(target, senv, param_types, search_set, depth)
        }
        TypedExprKind::Some(a)
        | TypedExprKind::Count(a)
        | TypedExprKind::Sum(a)
        | TypedExprKind::Rem { expr: a, .. }
        | TypedExprKind::TupleIndex { target: a, .. }
        | TypedExprKind::Unary { expr: a, .. }
        | TypedExprKind::Pow { base: a, .. }
        | TypedExprKind::OwnedAll { owner: a, .. } => {
            scan_expr_mutable(a, senv, param_types, search_set, depth)
        }
        TypedExprKind::Let {
            name,
            value: a,
            body: b,
        } => {
            if scan_expr_mutable(a, senv, param_types, search_set, depth) {
                return true;
            }
            let mut sub_pt = param_types.clone();
            if let TypedExprKind::Var(orig) = &a.kind
                && let Some(&tq) = param_types.get(orig.as_str())
            {
                sub_pt.insert(name.as_str(), tq);
            }
            let mut sub_sv = search_set.clone();
            sub_sv.remove(name.as_str());
            scan_expr_mutable(b, senv, &sub_pt, &sub_sv, depth)
        }
        TypedExprKind::Binary { lhs: a, rhs: b, .. }
        | TypedExprKind::Index {
            target: a,
            index: b,
        } => {
            scan_expr_mutable(a, senv, param_types, search_set, depth)
                || scan_expr_mutable(b, senv, param_types, search_set, depth)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            scan_expr_mutable(cond, senv, param_types, search_set, depth)
                || scan_expr_mutable(then_branch, senv, param_types, search_set, depth)
                || scan_expr_mutable(else_branch, senv, param_types, search_set, depth)
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::ListLit(xs)
        | TypedExprKind::SetLit(xs)
        | TypedExprKind::Ctor { args: xs, .. } => xs
            .iter()
            .any(|x| scan_expr_mutable(x, senv, param_types, search_set, depth)),
        TypedExprKind::FnCall { callee, args } => {
            scan_expr_mutable(callee, senv, param_types, search_set, depth)
                || args
                    .iter()
                    .any(|a| scan_expr_mutable(a, senv, param_types, search_set, depth))
        }
        TypedExprKind::ListComp {
            elem,
            var,
            iter,
            filter,
            ..
        }
        | TypedExprKind::SetComp {
            elem,
            var,
            iter,
            filter,
            ..
        } => {
            if scan_expr_mutable(iter, senv, param_types, search_set, depth) {
                return true;
            }
            let mut sub_sv = search_set.clone();
            sub_sv.remove(var.as_str());
            filter
                .as_ref()
                .is_some_and(|f| scan_expr_mutable(f, senv, param_types, &sub_sv, depth))
                || scan_expr_mutable(elem, senv, param_types, &sub_sv, depth)
        }
        TypedExprKind::Match { scrutinee, arms } => {
            scan_expr_mutable(scrutinee, senv, param_types, search_set, depth)
                || arms
                    .iter()
                    .any(|a| scan_expr_mutable(&a.body, senv, param_types, search_set, depth))
        }
        TypedExprKind::Quant {
            var, domain, body, ..
        } => {
            let d_hit = match domain {
                TypedQuantDomain::Collection(e) => {
                    scan_expr_mutable(e, senv, param_types, search_set, depth)
                }
                TypedQuantDomain::Type(_) => false,
            };
            if d_hit {
                return true;
            }
            let mut next_pt = param_types.clone();
            let mut next_sv = search_set.clone();
            next_sv.remove(var.as_str());
            if let TypedQuantDomain::Type(rty) = domain
                && let Some(tq) = entity_or_arrow_qname(rty)
            {
                next_pt.insert(var.as_str(), tq);
            } else {
                next_pt.remove(var.as_str());
            }
            scan_expr_mutable(body, senv, &next_pt, &next_sv, depth)
        }
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shigure_bridge::CompileCtx;
    use crate::{SolveRequest, compile_and_run_solve};
    use archsig_common::control::Control;
    use archsig_ir::{SourceFreshness, Verdict};
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::SourceFile;

    #[test]
    fn chained_field_access_when_guard_and_unknown_view_fail_closed() {
        let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
            .to_owned();
        let sch = r#"
schema S version 1 {
  entity Parent "pa" { active: Bool "active"; }
  entity Child "ch" { parent: Ref<Parent> "parent"; k: Q "k"; }
}
"#
        .to_owned();
        let law = r#"
law L using S {
  invariant required req(c: Child) when c.parent.active { c.k == 10 }
  change chg(p: Parent, a: Bool) {
    allow p.active = a;
    goal p.active' == true;
  }
}
"#
        .to_owned();
        let map = r#"
archmap M using S {
  origin o0 observed via runtime_observation @ "s.rs:1";
  snapshot s1 by o0 {
    subject p1: Parent { active = false; }
    subject ch1: Child { parent = @s1/p1; k = 99; }
  }
}
"#
        .to_owned();
        let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
        let f1 = SourceFile::new(1, "a.atoms".to_owned(), sch);
        let f2 = SourceFile::new(2, "a.law".to_owned(), law);
        let f3 = SourceFile::new(3, "a.archmap".to_owned(), map);
        let checked = check_bundle(
            vec![f0.clone(), f1.clone(), f2.clone(), f3.clone()],
            &parse_workspace_file(&f0).unwrap(),
            &[parse_schema_file(&f1).unwrap()],
            &[parse_law_file(&f2).unwrap()],
            &[parse_archmap_file(&f3).unwrap()],
            None,
        )
        .unwrap();
        let ir = archsig_ir::lower_bundle(&checked, None).unwrap();
        let inv = &ir.constraint_system.invariants["L.req"];
        let when_expr = inv.when_expr.as_ref().expect("when_expr");
        let mutable_type_fields =
            BTreeSet::from([("S.Parent".to_owned(), "active".to_owned())]);
        let ctx = MutableScanCtx {
            ir: &ir,
            module_name: "L",
            using_schemas: &["S".to_owned()],
            entity_params: &inv.entity_params,
            search_vars: &[],
            mutable_type_fields: &mutable_type_fields,
        };
        assert!(
            expr_touches_mutable_or_search(when_expr, &ctx),
            "chained `c.parent.active` in `when` guard must be detected as mutable"
        );

        let unknown_view = TypedExpr {
            ty: ResolvedType::Bool,
            kind: TypedExprKind::ViewCall {
                view_qname: "L.nonexistent_view".to_owned(),
                args: Vec::new(),
            },
        };
        assert!(
            expr_touches_mutable_or_search(&unknown_view, &ctx),
            "unknown ViewCall must fail closed"
        );

        let cctx = CompileCtx {
            ir: &ir,
            state_dir: None,
            control: &Control::unlimited(),
            no_cache: true,
            no_fsync: false,
            source_freshness: SourceFreshness::Fresh,
        };
        let (env, _) = compile_and_run_solve(
            &cctx,
            &SolveRequest {
                change: "L.chg".to_owned(),
                snapshot: Some("s1".to_owned()),
                targets: vec!["L.req".to_owned()],
                ..SolveRequest::default()
            },
        )
        .unwrap();
        assert_ne!(
            env.verdict,
            Verdict::Established,
            "mutable chained `when` guard must not vacate `req(ch1)` with k=99 as Established: {env:?}"
        );
    }
}
