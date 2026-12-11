//! 統一 Law DSL（`*.law`）静的型検査・DAG・再帰・構造検査（`law.md §1–§4`）。

mod change_corr;
mod migration;
mod recursion;

use crate::ast::expr::Expr;
use crate::ast::law::{
    ExposeClause, ExposeDecl, InvariantDecl, LawDecl, LawFile, LawModule, LawUse, OperationDecl,
    ViewDecl,
};
use crate::ast::types::{DeclRef, Param, RatOrIntLit};
use crate::check::dag::topo_sort_dag;
use crate::check::expr_type::{ExprCheckEnv, ViewSig, check_expr, resolve_field_access_with_owner};
use crate::check::schema::{CheckedSchemaCatalog, ResolvedType, resolve_type_in_schemas, span_err};
use crate::digest::format_resolved_type as fmt_ty;
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
pub use crate::typed::{
    CheckedChange, CheckedChangeClause, CheckedCorrClause, CheckedCorrespondence, CheckedExpose,
    CheckedExposeClause, CheckedInvariant, CheckedMigration, CheckedMigrationClause,
    CheckedOperation, CheckedParam, CheckedPostAssign, CheckedRat, CheckedSymRule, CheckedWordStep,
    TypedExpr,
};
use change_corr::{check_change_decl, check_correspondence_decl};
use migration::check_migration_decl;
use num_bigint::Sign;
use recursion::{check_structural_self_recursion, check_view_recursion_graph};
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedView {
    pub qname: String,
    pub short_name: String,
    pub params: Vec<CheckedParam>,
    pub ret_ty: ResolvedType,
    pub observe_cost: Option<CheckedRat>,
    pub body: TypedExpr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LawDeclKind {
    View,
    Expose,
    Invariant,
    Operation,
    Change,
    Correspondence,
    Migration,
}

impl LawDeclKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::View => "view",
            Self::Expose => "expose",
            Self::Invariant => "invariant",
            Self::Operation => "operation",
            Self::Change => "change",
            Self::Correspondence => "correspondence",
            Self::Migration => "migration",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedLawModule {
    pub name: String,
    pub using_schemas: Vec<String>,
    pub uses: Vec<LawUse>,
    pub views: BTreeMap<String, CheckedView>,
    pub exposes: BTreeMap<String, CheckedExpose>,
    pub invariants: BTreeMap<String, CheckedInvariant>,
    pub operations: BTreeMap<String, CheckedOperation>,
    pub changes: BTreeMap<String, CheckedChange>,
    pub correspondences: BTreeMap<String, CheckedCorrespondence>,
    pub migrations: BTreeMap<String, CheckedMigration>,
    pub decl_kinds: HashMap<String, LawDeclKind>,
    pub op_params: HashMap<String, Vec<ResolvedType>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedLawCatalog {
    pub modules: BTreeMap<String, CheckedLawModule>,
    pub topo_order: Vec<String>,
}

/// 複数の `.law` ファイルを検査し、トポロジカル順つきの `CheckedLawCatalog` を返す。
pub fn check_law_files(
    law_files: &[LawFile],
    schemas: &CheckedSchemaCatalog,
    files: &[SourceFile],
) -> LangResult<CheckedLawCatalog> {
    let mut raw_modules: BTreeMap<String, LawModule> = BTreeMap::new();
    for lf in law_files {
        for m in &lf.modules {
            if raw_modules.contains_key(&m.name) {
                return Err(span_err(
                    files,
                    m.span,
                    "duplicate_law_module",
                    format!("duplicate law module `{}`", m.name),
                ));
            }
            raw_modules.insert(m.name.clone(), m.clone());
        }
    }

    let topo_order = check_law_use_dag(&raw_modules, files)?;
    let mut modules: BTreeMap<String, CheckedLawModule> = BTreeMap::new();
    for mod_name in &topo_order {
        let raw = &raw_modules[mod_name];
        let checked = check_single_law_module(raw, schemas, &modules, files)?;
        modules.insert(mod_name.clone(), checked);
    }

    Ok(CheckedLawCatalog {
        modules,
        topo_order,
    })
}

fn check_law_use_dag(
    raw_modules: &BTreeMap<String, LawModule>,
    files: &[SourceFile],
) -> LangResult<Vec<String>> {
    topo_sort_dag(
        raw_modules.keys().map(String::as_str),
        |name| {
            let m = &raw_modules[name];
            let mut seen_targets = HashSet::new();
            let mut seen_aliases = HashSet::new();
            let use_targets: HashSet<&str> = m.uses.iter().map(|u| u.target.as_str()).collect();
            let mut nexts = Vec::with_capacity(m.uses.len());
            for u in &m.uses {
                if u.target == m.name {
                    return Err(span_err(
                        files,
                        u.span,
                        "law_use_cycle",
                        format!("law module `{}` cannot `use` itself", m.name),
                    ));
                }
                if !raw_modules.contains_key(&u.target) {
                    return Err(span_err(
                        files,
                        u.span,
                        "unknown_law_module",
                        format!("unknown law module `{}`", u.target),
                    ));
                }
                if !seen_targets.insert(u.target.clone()) {
                    return Err(span_err(
                        files,
                        u.span,
                        "duplicate_law_use",
                        format!("duplicate `use {}` in law module `{}`", u.target, m.name),
                    ));
                }
                if let Some(alias) = &u.alias
                    && (alias == &m.name
                        || use_targets.contains(alias.as_str())
                        || !seen_aliases.insert(alias.clone()))
                {
                    return Err(span_err(
                        files,
                        u.span,
                        "duplicate_law_alias",
                        format!("duplicate or conflicting alias `{alias}` in `{}`", m.name),
                    ));
                }
                nexts.push(u.target.as_str());
            }
            Ok(nexts)
        },
        |name| {
            span_err(
                files,
                raw_modules[name].span,
                "law_use_cycle",
                format!("cyclic `use` dependency involving law module `{name}`"),
            )
        },
    )
}

pub(super) struct ModuleScope {
    pub(crate) views: HashMap<String, ViewSig>,
    pub(crate) view_aliases: HashMap<String, String>,
    pub(crate) decl_targets: HashMap<String, (String, LawDeclKind)>,
    pub(crate) op_params: HashMap<String, (String, Vec<ResolvedType>)>,
    pub(crate) local_op_params: HashMap<String, Vec<ResolvedType>>,
    pub(crate) imported_op_params: HashMap<String, Vec<(String, Vec<ResolvedType>)>>,
}

fn check_single_law_module(
    m: &LawModule,
    schemas: &CheckedSchemaCatalog,
    prior: &BTreeMap<String, CheckedLawModule>,
    files: &[SourceFile],
) -> LangResult<CheckedLawModule> {
    let mut seen_using = HashSet::new();
    for s in &m.using_schemas {
        if !schemas.schemas.contains_key(s) {
            return Err(span_err(
                files,
                m.span,
                "unknown_schema",
                format!("unknown schema `{s}` in `law {}` `using`", m.name),
            ));
        }
        if !seen_using.insert(s.clone()) {
            return Err(span_err(
                files,
                m.span,
                "duplicate_using_schema",
                format!("duplicate `using {s}` in `law {}`", m.name),
            ));
        }
    }

    let mut scope = build_initial_scope(m, prior);
    let mut view_sigs: HashMap<String, (String, Vec<CheckedParam>, ResolvedType)> = HashMap::new();
    let mut local_decl_kinds = HashMap::new();

    // パス 1: 全宣言名の重複を検査し、`view` / `operation` のシグネチャを登録する。
    for decl in &m.decls {
        let (kind, name, span) = decl_meta(decl);
        if local_decl_kinds.insert(name.to_owned(), kind).is_some() {
            return Err(span_err(
                files,
                span,
                "duplicate_law_declaration",
                format!("duplicate declaration `{name}` in law module `{}`", m.name),
            ));
        }
        let fq = format!("{}.{name}", m.name);
        scope.decl_targets.insert(fq.clone(), (fq.clone(), kind));
        scope
            .decl_targets
            .insert(name.to_owned(), (fq.clone(), kind));

        match decl {
            LawDecl::View(v) => {
                let params = resolve_params(&v.params, &m.using_schemas, schemas, files)?;
                let bound_owners = collect_bound_owners(&params);
                let ret_ty = resolve_type_in_schemas(
                    &v.ret_ty,
                    &m.using_schemas,
                    schemas,
                    &bound_owners,
                    true,
                    files,
                )?;
                let sig = ViewSig {
                    qname: fq.clone(),
                    param_names: params.iter().map(|p| p.name.clone()).collect(),
                    params: params.iter().map(|p| p.ty.clone()).collect(),
                    ret: ret_ty.clone(),
                };
                scope.views.insert(fq.clone(), sig.clone());
                scope.views.insert(name.to_owned(), sig);
                view_sigs.insert(name.to_owned(), (fq, params, ret_ty));
            }
            LawDecl::Operation(op) => {
                let params = resolve_params(&op.params, &m.using_schemas, schemas, files)?;
                let ptys: Vec<ResolvedType> = params.iter().map(|p| p.ty.clone()).collect();
                scope
                    .op_params
                    .insert(fq.clone(), (fq.clone(), ptys.clone()));
                scope.op_params.insert(name.to_owned(), (fq, ptys.clone()));
                scope.local_op_params.insert(name.to_owned(), ptys);
            }
            _ => {}
        }
    }

    // view 同士の相互再帰を禁止し、各 view 本体の型と構造的再帰を検査する。
    check_view_recursion_graph(m, &scope, files)?;

    // パス 2: 各宣言の本体・節・型制約を検証し、スパン非依存の型付き宣言を構築する。
    let mut checked_views = BTreeMap::new();
    let mut checked_exposes = BTreeMap::new();
    let mut checked_invariants = BTreeMap::new();
    let mut checked_operations = BTreeMap::new();
    let mut checked_changes = BTreeMap::new();
    let mut checked_correspondences = BTreeMap::new();
    let mut checked_migrations = BTreeMap::new();

    for decl in &m.decls {
        match decl {
            LawDecl::View(v) => {
                let (fq, params, ret_ty) = view_sigs.remove(&v.name).expect("registered in pass 1");
                let cv = check_view_decl(
                    v,
                    CheckedViewHeader {
                        fq: fq.clone(),
                        params,
                        ret_ty,
                    },
                    &m.name,
                    &m.using_schemas,
                    schemas,
                    &scope,
                    files,
                )?;
                checked_views.insert(fq, cv);
            }
            LawDecl::Expose(ex) => {
                let ce = check_expose_decl(ex, &m.name, &m.using_schemas, schemas, &scope, files)?;
                checked_exposes.insert(ce.qname.clone(), ce);
            }
            LawDecl::Invariant(inv) => {
                let ci =
                    check_invariant_decl(inv, &m.name, &m.using_schemas, schemas, &scope, files)?;
                checked_invariants.insert(ci.qname.clone(), ci);
            }
            LawDecl::Operation(op) => {
                let co =
                    check_operation_decl(op, &m.name, &m.using_schemas, schemas, &scope, files)?;
                checked_operations.insert(co.qname.clone(), co);
            }
            LawDecl::Change(ch) => {
                let cc = check_change_decl(ch, &m.name, &m.using_schemas, schemas, &scope, files)?;
                checked_changes.insert(cc.qname.clone(), cc);
            }
            LawDecl::Correspondence(corr) => {
                let cc = check_correspondence_decl(
                    corr,
                    &m.name,
                    &m.using_schemas,
                    schemas,
                    &scope,
                    files,
                )?;
                checked_correspondences.insert(cc.qname.clone(), cc);
            }
            LawDecl::Migration(mig) => {
                let cm =
                    check_migration_decl(mig, &m.name, &m.using_schemas, schemas, &scope, files)?;
                checked_migrations.insert(cm.qname.clone(), cm);
            }
        }
    }

    Ok(CheckedLawModule {
        name: m.name.clone(),
        using_schemas: m.using_schemas.clone(),
        uses: m.uses.clone(),
        views: checked_views,
        exposes: checked_exposes,
        invariants: checked_invariants,
        operations: checked_operations,
        changes: checked_changes,
        correspondences: checked_correspondences,
        migrations: checked_migrations,
        decl_kinds: local_decl_kinds,
        op_params: scope.local_op_params,
    })
}

fn build_initial_scope(m: &LawModule, prior: &BTreeMap<String, CheckedLawModule>) -> ModuleScope {
    let mut scope = ModuleScope {
        views: HashMap::new(),
        view_aliases: HashMap::new(),
        decl_targets: HashMap::new(),
        op_params: HashMap::new(),
        local_op_params: HashMap::new(),
        imported_op_params: HashMap::new(),
    };
    for u in &m.uses {
        if let Some(alias) = &u.alias {
            scope.view_aliases.insert(alias.clone(), u.target.clone());
        }
        if let Some(target_mod) = prior.get(&u.target) {
            for (fq, cv) in &target_mod.views {
                scope.views.insert(
                    fq.clone(),
                    ViewSig {
                        qname: cv.qname.clone(),
                        param_names: cv.params.iter().map(|p| p.name.clone()).collect(),
                        params: cv.params.iter().map(|p| p.ty.clone()).collect(),
                        ret: cv.ret_ty.clone(),
                    },
                );
            }
            for (dname, kind) in &target_mod.decl_kinds {
                let fq = format!("{}.{dname}", u.target);
                scope.decl_targets.insert(fq.clone(), (fq, *kind));
            }
            for (op_name, ptys) in &target_mod.op_params {
                let fq = format!("{}.{op_name}", u.target);
                scope
                    .op_params
                    .insert(fq.clone(), (fq.clone(), ptys.clone()));
                if u.alias.is_none() {
                    scope
                        .imported_op_params
                        .entry(op_name.clone())
                        .or_default()
                        .push((fq, ptys.clone()));
                }
            }
        }
    }
    scope
}

fn decl_meta(decl: &LawDecl) -> (LawDeclKind, &str, Span) {
    match decl {
        LawDecl::View(v) => (LawDeclKind::View, &v.name, v.span),
        LawDecl::Expose(e) => (LawDeclKind::Expose, &e.name, e.span),
        LawDecl::Invariant(i) => (LawDeclKind::Invariant, &i.name, i.span),
        LawDecl::Operation(o) => (LawDeclKind::Operation, &o.name, o.span),
        LawDecl::Change(c) => (LawDeclKind::Change, &c.name, c.span),
        LawDecl::Correspondence(c) => (LawDeclKind::Correspondence, &c.name, c.span),
        LawDecl::Migration(m) => (LawDeclKind::Migration, &m.name, m.span),
    }
}

pub(super) fn resolve_params(
    params: &[Param],
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    files: &[SourceFile],
) -> LangResult<Vec<CheckedParam>> {
    let mut out = Vec::with_capacity(params.len());
    let mut seen = HashSet::new();
    let mut bound_owners = HashMap::new();
    for p in params {
        if !seen.insert(p.name.clone()) {
            return Err(span_err(
                files,
                p.span,
                "duplicate_parameter",
                format!("duplicate parameter `{}`", p.name),
            ));
        }
        let ty =
            resolve_type_in_schemas(&p.ty, using_schemas, schemas, &bound_owners, true, files)?;
        if let ResolvedType::Entity(eq) = &ty {
            bound_owners.insert(p.name.clone(), eq.clone());
        }
        out.push(CheckedParam {
            name: p.name.clone(),
            ty,
            span: p.span,
        });
    }
    Ok(out)
}

fn collect_bound_owners(params: &[CheckedParam]) -> HashMap<String, String> {
    let mut owners = HashMap::new();
    for p in params {
        if let ResolvedType::Entity(eq) = &p.ty {
            owners.insert(p.name.clone(), eq.clone());
        }
    }
    owners
}

pub(super) fn make_expr_env<'a>(
    params: &[CheckedParam],
    using_schemas: &'a [String],
    schemas: &'a CheckedSchemaCatalog,
    scope: &'a ModuleScope,
    allow_prime: bool,
) -> ExprCheckEnv<'a> {
    let mut vars = HashMap::new();
    let mut bound_owners = HashMap::new();
    for p in params {
        if let ResolvedType::Entity(eq) = &p.ty {
            bound_owners.insert(p.name.clone(), eq.clone());
        }
        vars.insert(p.name.clone(), p.ty.clone());
    }
    ExprCheckEnv {
        using_schemas,
        catalog: schemas,
        vars,
        bound_owners,
        views: &scope.views,
        view_aliases: &scope.view_aliases,
        allow_prime,
        allow_views: true,
        next_anon_owner: 0,
        depth: 0,
    }
}

pub(super) fn check_nonneg_cost(
    cost: &RatOrIntLit,
    span: Span,
    files: &[SourceFile],
) -> LangResult<CheckedRat> {
    let checked = match cost {
        RatOrIntLit::Int(n) => {
            if n.sign() == Sign::Minus {
                return Err(span_err(
                    files,
                    span,
                    "negative_cost",
                    "cost / observe_cost cannot be negative",
                ));
            }
            CheckedRat::from_int(n.clone())
        }
        RatOrIntLit::Rat { num, den } => {
            if den.sign() == Sign::NoSign {
                return Err(span_err(
                    files,
                    span,
                    "zero_denominator",
                    "cost rational cannot have zero denominator",
                ));
            }
            if num.sign() == Sign::Minus || den.sign() == Sign::Minus {
                return Err(span_err(
                    files,
                    span,
                    "negative_cost",
                    "cost / observe_cost cannot be negative",
                ));
            }
            CheckedRat::try_new(num.clone(), den.clone())
                .expect("non-zero denominator checked above")
        }
    };
    Ok(checked)
}

pub(super) fn check_bool_expr(
    expr: &Expr,
    env: &mut ExprCheckEnv<'_>,
    context: &str,
    files: &[SourceFile],
) -> LangResult<TypedExpr> {
    let typed = check_expr(expr, Some(&ResolvedType::Bool), env, files)?;
    if typed.ty != ResolvedType::Bool {
        return Err(span_err(
            files,
            expr.span,
            "type_mismatch",
            format!("{context} expects `Bool`, found `{}`", fmt_ty(&typed.ty)),
        ));
    }
    Ok(typed)
}

struct CheckedViewHeader {
    fq: String,
    params: Vec<CheckedParam>,
    ret_ty: ResolvedType,
}

fn check_view_decl(
    v: &ViewDecl,
    header: CheckedViewHeader,
    mod_name: &str,
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<CheckedView> {
    let CheckedViewHeader { fq, params, ret_ty } = header;
    let observe_cost = v
        .observe_cost
        .as_ref()
        .map(|cost| check_nonneg_cost(cost, v.span, files))
        .transpose()?;
    let mut env = make_expr_env(&params, using_schemas, schemas, scope, false);
    let body = check_expr(&v.body, Some(&ret_ty), &mut env, files)?;
    if body.ty != ret_ty {
        return Err(span_err(
            files,
            v.body.span,
            "type_mismatch",
            format!(
                "view `{}` body has type `{}`, expected `{}`",
                v.name,
                fmt_ty(&body.ty),
                fmt_ty(&ret_ty)
            ),
        ));
    }
    check_structural_self_recursion(v, &params, mod_name, &scope.view_aliases, files)?;
    Ok(CheckedView {
        qname: fq,
        short_name: v.name.clone(),
        params,
        ret_ty,
        observe_cost,
        body,
    })
}

fn check_expose_decl(
    ex: &ExposeDecl,
    mod_name: &str,
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<CheckedExpose> {
    let params = resolve_params(&ex.params, using_schemas, schemas, files)?;
    let mut env = make_expr_env(&params, using_schemas, schemas, scope, false);
    let when_expr = ex
        .when_expr
        .as_ref()
        .map(|w| check_bool_expr(w, &mut env, "`expose` `when` guard", files))
        .transpose()?;
    let mut has_reads = false;
    let mut clauses = Vec::with_capacity(ex.clauses.len());
    for clause in &ex.clauses {
        match clause {
            ExposeClause::Reads { exprs, .. } => {
                has_reads = true;
                let mut typed_exprs = Vec::with_capacity(exprs.len());
                for e in exprs {
                    typed_exprs.push(check_expr(e, None, &mut env, files)?);
                }
                clauses.push(CheckedExposeClause::Reads(typed_exprs));
            }
            ExposeClause::OptionalReads { expr, cost, .. } => {
                let typed = check_expr(expr, None, &mut env, files)?;
                let checked_cost = cost
                    .as_ref()
                    .map(|c| check_nonneg_cost(c, expr.span, files))
                    .transpose()?;
                clauses.push(CheckedExposeClause::OptionalReads {
                    expr: typed,
                    cost: checked_cost,
                });
            }
            ExposeClause::ObserveCost { expr, cost, span } => {
                let typed = check_expr(expr, None, &mut env, files)?;
                let checked_cost = check_nonneg_cost(cost, *span, files)?;
                clauses.push(CheckedExposeClause::ObserveCost {
                    expr: typed,
                    cost: checked_cost,
                });
            }
        }
    }
    if !has_reads {
        return Err(span_err(
            files,
            ex.span,
            "empty_expose",
            format!(
                "`expose {}` must declare at least one `reads` clause",
                ex.name
            ),
        ));
    }
    Ok(CheckedExpose {
        qname: format!("{mod_name}.{}", ex.name),
        short_name: ex.name.clone(),
        params,
        when_expr,
        clauses,
    })
}

fn check_invariant_decl(
    inv: &InvariantDecl,
    mod_name: &str,
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<CheckedInvariant> {
    let params = resolve_params(&inv.params, using_schemas, schemas, files)?;
    let mut env = make_expr_env(&params, using_schemas, schemas, scope, false);
    let when_expr = inv
        .when_expr
        .as_ref()
        .map(|w| check_bool_expr(w, &mut env, "`invariant` `when` guard", files))
        .transpose()?;
    let body = check_bool_expr(&inv.body, &mut env, "`invariant` body", files)?;
    Ok(CheckedInvariant {
        qname: format!("{mod_name}.{}", inv.name),
        short_name: inv.name.clone(),
        role: inv.role,
        params,
        when_expr,
        body,
    })
}

fn check_operation_decl(
    op: &OperationDecl,
    mod_name: &str,
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<CheckedOperation> {
    let params = resolve_params(&op.params, using_schemas, schemas, files)?;
    let mut env = make_expr_env(&params, using_schemas, schemas, scope, false);
    let when_expr = op
        .when_expr
        .as_ref()
        .map(|w| check_bool_expr(w, &mut env, "`operation` `when` guard", files))
        .transpose()?;
    let mut seen_targets = HashSet::new();
    let mut post_assigns = Vec::with_capacity(op.post_assigns.len());
    for pa in &op.post_assigns {
        if !seen_targets.insert((pa.target.clone(), pa.field.clone())) {
            return Err(span_err(
                files,
                pa.span,
                "duplicate_post_assign",
                format!(
                    "duplicate post assignment `{}.{}` in operation `{}`",
                    pa.target, pa.field, op.name
                ),
            ));
        }
        let (owner_type_qname, field_ty) =
            check_param_field(&pa.target, &pa.field, pa.span, &env, schemas, files)?;
        let rhs = check_expr(&pa.value, Some(&field_ty), &mut env, files)?;
        if rhs.ty != field_ty {
            return Err(span_err(
                files,
                pa.value.span,
                "type_mismatch",
                format!(
                    "post-state `{}.{}'` expects `{}`, got `{}`",
                    pa.target,
                    pa.field,
                    fmt_ty(&field_ty),
                    fmt_ty(&rhs.ty)
                ),
            ));
        }
        post_assigns.push(CheckedPostAssign {
            target: pa.target.clone(),
            owner_type_qname,
            field: pa.field.clone(),
            value: rhs,
        });
    }
    Ok(CheckedOperation {
        qname: format!("{mod_name}.{}", op.name),
        short_name: op.name.clone(),
        params,
        when_expr,
        post_assigns,
    })
}

pub(super) fn resolve_decl_ref(
    dref: &DeclRef,
    scope: &ModuleScope,
    span: Span,
    files: &[SourceFile],
) -> LangResult<(String, LawDeclKind)> {
    let key = match &dref.module {
        Some(m) => {
            let target = scope.view_aliases.get(m).map(String::as_str).unwrap_or(m);
            format!("{target}.{}", dref.name)
        }
        None => dref.name.clone(),
    };
    scope.decl_targets.get(&key).cloned().ok_or_else(|| {
        span_err(
            files,
            span,
            "unknown_law_declaration",
            format!("unknown law declaration `{}`", dref.joined()),
        )
    })
}

pub(super) fn check_op_ref(
    name: &str,
    scope: &ModuleScope,
    span: Span,
    files: &[SourceFile],
) -> LangResult<(String, Vec<ResolvedType>)> {
    if let Some((qname, ptys)) = scope.op_params.get(name) {
        return Ok((qname.clone(), ptys.clone()));
    }
    if let Some(cands) = scope.imported_op_params.get(name) {
        if cands.len() == 1 {
            return Ok((cands[0].0.clone(), cands[0].1.clone()));
        }
        let choices: Vec<&str> = cands.iter().map(|(q, _)| q.as_str()).collect();
        return Err(span_err(
            files,
            span,
            "ambiguous_operation",
            format!(
                "ambiguous operation `{name}` (candidates: {})",
                choices.join(", ")
            ),
        ));
    }
    Err(span_err(
        files,
        span,
        "unknown_operation",
        format!("unknown operation `{name}`"),
    ))
}

pub(super) fn check_param_field(
    target: &str,
    field: &str,
    span: Span,
    env: &ExprCheckEnv<'_>,
    schemas: &CheckedSchemaCatalog,
    files: &[SourceFile],
) -> LangResult<(String, ResolvedType)> {
    let target_ty = env.vars.get(target).ok_or_else(|| {
        span_err(
            files,
            span,
            "unknown_identifier",
            format!("unknown parameter `{target}`"),
        )
    })?;
    resolve_field_access_with_owner(target_ty, Some(target), field, span, schemas, files)
}
