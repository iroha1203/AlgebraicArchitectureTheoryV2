//! Schema DSL（`*.atoms`）静的検査・カタログ構築（`definitions.md §2, §4`）。

use crate::ast::schema::{
    AlignDecl, ArrowDecl, DataDecl, EntityDecl, FieldDecl, SchemaDecl, SchemaFile, SchemaItem,
};
use crate::ast::types::TypeRef;
use crate::check::conclusion_injection::{
    check_conclusion_injection_into, reject_conclusion_injection,
};
use crate::check::dag::topo_sort_dag;
use crate::check::type_resolve::{
    OwnerContext, ResolveTypeCtx, TypeDeclKind, check_recursive_data_types, resolve_type_expr,
    validate_all_map_keys,
};
pub use crate::check::type_resolve::{
    ResolvedType, resolve_type_in_schemas, resolve_type_ref_in_schemas,
};
use crate::error::{LangError, LangResult};
use crate::span::{SourceFile, Span};
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedField {
    pub name: String,
    pub ty: ResolvedType,
    pub meaning: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedEntity {
    pub qname: String,
    pub short_name: String,
    pub schema: String,
    pub owned_by: Option<(String, String)>,
    pub meaning: Option<String>,
    pub fields: Vec<CheckedField>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedArrow {
    pub qname: String,
    pub short_name: String,
    pub schema: String,
    pub owned_by: (String, String),
    pub from_entity: String,
    pub to_entity: String,
    pub meaning: Option<String>,
    pub fields: Vec<CheckedField>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedCtor {
    pub name: String,
    pub qname: String,
    pub args: Vec<ResolvedType>,
    pub meaning: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedData {
    pub qname: String,
    pub short_name: String,
    pub schema: String,
    pub meaning: Option<String>,
    pub ctors: Vec<CheckedCtor>,
    pub is_finite: bool,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedAlign {
    pub from_type: String,
    pub from_field: String,
    pub to_type: String,
    pub to_field: String,
    pub meaning: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedSchemaUse {
    pub target: String,
    pub alias: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedSchema {
    pub name: String,
    pub version: u64,
    pub uses: Vec<CheckedSchemaUse>,
    pub entities: BTreeMap<String, CheckedEntity>,
    pub arrows: BTreeMap<String, CheckedArrow>,
    pub data_types: BTreeMap<String, CheckedData>,
    pub aligns: Vec<CheckedAlign>,
    pub raw_ast: SchemaDecl,
    pub span: Span,
}

/// ワークスペース全体の検証済み語彙カタログ。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedSchemaCatalog {
    pub schemas: BTreeMap<String, CheckedSchema>,
    pub topo_order: Vec<String>,
    pub entities: BTreeMap<String, CheckedEntity>,
    pub arrows: BTreeMap<String, CheckedArrow>,
    pub data_types: BTreeMap<String, CheckedData>,
    pub(crate) decl_kinds: HashMap<String, TypeDeclKind>,
    pub(crate) entity_owners: HashMap<String, Option<String>>,
    pub(crate) arrow_owners: HashMap<String, String>,
}

impl CheckedSchemaCatalog {
    /// `type_qname`（entity または arrow）の所有者型完全修飾名を返す。
    pub(crate) fn expected_owner_type(&self, type_qname: &str) -> Option<&str> {
        if let Some(arr) = self.arrows.get(type_qname) {
            Some(arr.owned_by.1.as_str())
        } else if let Some(ent) = self.entities.get(type_qname) {
            ent.owned_by.as_ref().map(|(_, o)| o.as_str())
        } else {
            None
        }
    }

    /// entity / arrow のフィールドまたは arrow 端点（`.from` / `.to`）の型を解決する。
    ///
    /// `owners = Some((self_owner, parent_owner))` を渡すと arrow 端点を `Ref` / `Owned` へ解決し
    /// フィールド型内の `self`・親所有者パラメータを再束縛する。`owners = None` なら未束縛の raw 型を返す。
    pub(crate) fn resolve_member_type(
        &self,
        type_qname: &str,
        field: &str,
        owners: Option<(&str, &str)>,
        span: Span,
        files: &[SourceFile],
    ) -> LangResult<ResolvedType> {
        if let Some(ent) = self.entities.get(type_qname) {
            if field == "from" || field == "to" {
                return Err(span_err(
                    files,
                    span,
                    "invalid_field_access",
                    format!(
                        "`.{field}` endpoint access is only allowed on `arrow` types, not `{type_qname}`"
                    ),
                ));
            }
            let Some(f) = ent.fields.iter().find(|f| f.name == field) else {
                return Err(span_err(
                    files,
                    span,
                    "unknown_field",
                    format!("entity `{type_qname}` has no field `{field}`"),
                ));
            };
            if let Some((self_owner, parent_owner)) = owners {
                let mut pairs = vec![("self", self_owner)];
                if let Some((param_name, _)) = &ent.owned_by {
                    pairs.push((param_name.as_str(), parent_owner));
                }
                return Ok(f.ty.rebind_owners(&pairs));
            }
            return Ok(f.ty.clone());
        }
        if let Some(arr) = self.arrows.get(type_qname) {
            if field == "from" || field == "to" {
                let ep = if field == "from" {
                    &arr.from_entity
                } else {
                    &arr.to_entity
                };
                return Ok(match owners {
                    Some((_, parent_owner)) if ep != &arr.owned_by.1 => ResolvedType::Owned {
                        target: ep.clone(),
                        owner: parent_owner.to_owned(),
                    },
                    Some(_) => ResolvedType::Ref(ep.clone()),
                    None => ResolvedType::Entity(ep.clone()),
                });
            }
            let Some(f) = arr.fields.iter().find(|f| f.name == field) else {
                return Err(span_err(
                    files,
                    span,
                    "unknown_field",
                    format!("arrow `{type_qname}` has no field `{field}`"),
                ));
            };
            if let Some((self_owner, parent_owner)) = owners {
                let pairs = [
                    ("self", self_owner),
                    (arr.owned_by.0.as_str(), parent_owner),
                ];
                return Ok(f.ty.rebind_owners(&pairs));
            }
            return Ok(f.ty.clone());
        }
        Err(span_err(
            files,
            span,
            "invalid_field_access",
            format!("`{type_qname}` is not an entity or arrow"),
        ))
    }
}

struct OwnershipTables {
    decl_kinds: HashMap<String, TypeDeclKind>,
    entity_owners: HashMap<String, Option<String>>,
    arrow_owners: HashMap<String, String>,
}

fn check_all_schema_conclusion_injections(
    schema_files: &[SchemaFile],
    files: &[SourceFile],
) -> LangResult<()> {
    let mut errs = Vec::new();
    for sf in schema_files {
        for s in &sf.schemas {
            check_conclusion_injection_into(&s.name, "schema", s.span, files, &mut errs);
            for item in &s.items {
                match item {
                    SchemaItem::Entity(e) => {
                        check_conclusion_injection_into(
                            &e.name, "entity", e.span, files, &mut errs,
                        );
                        for f in &e.fields {
                            check_conclusion_injection_into(
                                &f.name, "field", f.span, files, &mut errs,
                            );
                        }
                    }
                    SchemaItem::Arrow(a) => {
                        check_conclusion_injection_into(&a.name, "arrow", a.span, files, &mut errs);
                        for f in &a.fields {
                            check_conclusion_injection_into(
                                &f.name, "field", f.span, files, &mut errs,
                            );
                        }
                    }
                    SchemaItem::Data(d) => {
                        check_conclusion_injection_into(&d.name, "data", d.span, files, &mut errs);
                        for c in &d.ctors {
                            check_conclusion_injection_into(
                                &c.name,
                                "constructor",
                                c.span,
                                files,
                                &mut errs,
                            );
                        }
                    }
                    SchemaItem::Align(_) => {}
                }
            }
        }
    }
    if let Some(combined) = LangError::combine(errs) {
        return Err(combined);
    }
    Ok(())
}

pub fn check_schema_files(
    schema_files: &[SchemaFile],
    files: &[SourceFile],
) -> LangResult<CheckedSchemaCatalog> {
    check_all_schema_conclusion_injections(schema_files, files)?;
    let mut raw_schemas: BTreeMap<String, SchemaDecl> = BTreeMap::new();
    for sf in schema_files {
        for s in &sf.schemas {
            reject_conclusion_injection(&s.name, "schema", s.span, files)?;
            if raw_schemas.contains_key(&s.name) {
                return Err(span_err(
                    files,
                    s.span,
                    "duplicate_schema",
                    format!("duplicate schema `{}`", s.name),
                ));
            }
            raw_schemas.insert(s.name.clone(), s.clone());
        }
    }

    let topo_order = check_schema_use_dag(&raw_schemas, files)?;
    let mut tables = OwnershipTables {
        decl_kinds: HashMap::new(),
        entity_owners: HashMap::new(),
        arrow_owners: HashMap::new(),
    };
    register_all_schema_items(&topo_order, &raw_schemas, &mut tables.decl_kinds, files)?;

    let mut schema_scopes = HashMap::new();
    for sname in &topo_order {
        schema_scopes.insert(
            sname.clone(),
            collect_schema_scope(&raw_schemas[sname], files)?,
        );
    }

    resolve_ownership_tables(
        &topo_order,
        &raw_schemas,
        &schema_scopes,
        &mut tables,
        files,
    )?;

    let mut checked_schemas = BTreeMap::new();
    let mut all_entities = BTreeMap::new();
    let mut all_arrows = BTreeMap::new();
    let mut all_data = BTreeMap::new();

    for sname in &topo_order {
        let s = &raw_schemas[sname];
        let (aliases, visible) = &schema_scopes[sname];
        let mut s_entities = BTreeMap::new();
        let mut s_arrows = BTreeMap::new();
        let mut s_data = BTreeMap::new();
        let mut s_aligns = Vec::new();

        for item in &s.items {
            match item {
                SchemaItem::Entity(e) => {
                    let ce = check_entity_decl(sname, e, aliases, visible, &tables, files)?;
                    all_entities.insert(ce.qname.clone(), ce.clone());
                    s_entities.insert(ce.qname.clone(), ce);
                }
                SchemaItem::Arrow(a) => {
                    let ca = check_arrow_decl(sname, a, aliases, visible, &tables, files)?;
                    all_arrows.insert(ca.qname.clone(), ca.clone());
                    s_arrows.insert(ca.qname.clone(), ca);
                }
                SchemaItem::Data(d) => {
                    let cd = check_data_decl(sname, d, aliases, visible, &tables, files)?;
                    all_data.insert(cd.qname.clone(), cd.clone());
                    s_data.insert(cd.qname.clone(), cd);
                }
                SchemaItem::Align(al) => {
                    let ctx =
                        make_schema_ctx(sname, aliases, visible, &tables, OwnerContext::SchemaData);
                    s_aligns.push(check_align_decl(al, &ctx, files)?);
                }
            }
        }

        let uses = s
            .uses
            .iter()
            .map(|u| CheckedSchemaUse {
                target: u.target.clone(),
                alias: u.alias.clone(),
            })
            .collect();
        checked_schemas.insert(
            sname.clone(),
            CheckedSchema {
                name: sname.clone(),
                version: s.version,
                uses,
                entities: s_entities,
                arrows: s_arrows,
                data_types: s_data,
                aligns: s_aligns,
                raw_ast: s.clone(),
                span: s.span,
            },
        );
    }

    check_align_fields(&checked_schemas, &all_entities, &all_arrows, files)?;
    check_recursive_data_types(&mut all_data, &mut checked_schemas, files)?;
    validate_all_map_keys(&all_entities, &all_arrows, &all_data, files)?;

    Ok(CheckedSchemaCatalog {
        schemas: checked_schemas,
        topo_order,
        entities: all_entities,
        arrows: all_arrows,
        data_types: all_data,
        decl_kinds: tables.decl_kinds,
        entity_owners: tables.entity_owners,
        arrow_owners: tables.arrow_owners,
    })
}

fn collect_schema_scope(
    s: &SchemaDecl,
    files: &[SourceFile],
) -> LangResult<(HashMap<String, String>, HashSet<String>)> {
    let mut aliases = HashMap::new();
    let mut visible = HashSet::new();
    visible.insert(s.name.clone());
    for u in &s.uses {
        if !visible.insert(u.target.clone()) {
            return Err(span_err(
                files,
                u.span,
                "duplicate_schema_use",
                format!("duplicate `use {}` in schema `{}`", u.target, s.name),
            ));
        }
        if let Some(a) = &u.alias
            && aliases.insert(a.clone(), u.target.clone()).is_some()
        {
            return Err(span_err(
                files,
                u.span,
                "duplicate_alias",
                format!("duplicate schema alias `{a}` in `{}`", s.name),
            ));
        }
    }
    Ok((aliases, visible))
}

fn register_all_schema_items(
    topo_order: &[String],
    raw_schemas: &BTreeMap<String, SchemaDecl>,
    decl_kinds: &mut HashMap<String, TypeDeclKind>,
    files: &[SourceFile],
) -> LangResult<()> {
    for name in topo_order {
        let schema = &raw_schemas[name];
        let mut local_names = HashSet::new();
        for item in &schema.items {
            let (short, kind_label, kind, span, meaning) = match item {
                SchemaItem::Entity(e) => (
                    &e.name,
                    "entity",
                    TypeDeclKind::Entity,
                    e.span,
                    e.meaning.as_deref(),
                ),
                SchemaItem::Arrow(a) => (
                    &a.name,
                    "arrow",
                    TypeDeclKind::Arrow,
                    a.span,
                    a.meaning.as_deref(),
                ),
                SchemaItem::Data(d) => (
                    &d.name,
                    "data",
                    TypeDeclKind::Data,
                    d.span,
                    d.meaning.as_deref(),
                ),
                SchemaItem::Align(al) => {
                    check_non_empty_meaning(&al.meaning, "align", "align", al.span, files)?;
                    continue;
                }
            };
            reject_conclusion_injection(short, kind_label, span, files)?;
            if !local_names.insert(short.clone()) {
                return Err(span_err(
                    files,
                    span,
                    "duplicate_declaration",
                    format!("duplicate declaration `{short}` in schema `{name}`"),
                ));
            }
            decl_kinds.insert(format!("{name}.{short}"), kind);
            if let Some(m) = meaning {
                check_non_empty_meaning(m, kind_label, short, span, files)?;
            }
        }
    }
    Ok(())
}

fn resolve_ownership_tables(
    topo_order: &[String],
    raw_schemas: &BTreeMap<String, SchemaDecl>,
    schema_scopes: &HashMap<String, (HashMap<String, String>, HashSet<String>)>,
    tables: &mut OwnershipTables,
    files: &[SourceFile],
) -> LangResult<()> {
    for sname in topo_order {
        let s = &raw_schemas[sname];
        let (aliases, visible) = &schema_scopes[sname];
        for item in &s.items {
            match item {
                SchemaItem::Entity(e) => {
                    let qname = format!("{sname}.{}", e.name);
                    let owner_q = if let Some(own) = &e.owned_by {
                        let ctx = make_schema_ctx(
                            sname,
                            aliases,
                            visible,
                            tables,
                            OwnerContext::SchemaData,
                        );
                        let (oq, okind) = ctx.resolve_type_ref(&own.owner_type, files)?;
                        if okind != TypeDeclKind::Entity {
                            return Err(span_err(
                                files,
                                own.span,
                                "invalid_owner_type",
                                format!("owner `{oq}` of entity `{qname}` must be an `entity`"),
                            ));
                        }
                        if oq == qname {
                            return Err(span_err(
                                files,
                                own.span,
                                "self_ownership_forbidden",
                                format!("entity `{qname}` cannot be owned by itself"),
                            ));
                        }
                        Some(oq)
                    } else {
                        None
                    };
                    tables.entity_owners.insert(qname, owner_q);
                }
                SchemaItem::Arrow(a) => {
                    let qname = format!("{sname}.{}", a.name);
                    let (oq, okind) = {
                        let ctx = make_schema_ctx(
                            sname,
                            aliases,
                            visible,
                            tables,
                            OwnerContext::SchemaData,
                        );
                        ctx.resolve_type_ref(&a.owned_by.owner_type, files)?
                    };
                    if okind != TypeDeclKind::Entity {
                        return Err(span_err(
                            files,
                            a.owned_by.span,
                            "invalid_owner_type",
                            format!("owner `{oq}` of arrow `{qname}` must be an `entity`"),
                        ));
                    }
                    tables.arrow_owners.insert(qname, oq);
                }
                _ => {}
            }
        }
    }
    for (qname, owner_opt) in &tables.entity_owners {
        if let Some(owner_q) = owner_opt
            && tables
                .entity_owners
                .get(owner_q)
                .and_then(|x| x.as_ref())
                .is_some()
        {
            return Err(span_err(
                files,
                find_item_span(raw_schemas, qname),
                "multi_level_ownership_forbidden",
                format!(
                    "entity `{qname}` is owned by `{owner_q}` which itself has `owned by` (single-level ownership only)"
                ),
            ));
        }
    }
    for (qname, owner_q) in &tables.arrow_owners {
        if tables
            .entity_owners
            .get(owner_q)
            .and_then(|x| x.as_ref())
            .is_some()
        {
            return Err(span_err(
                files,
                find_item_span(raw_schemas, qname),
                "multi_level_ownership_forbidden",
                format!("arrow `{qname}` must be owned by a root entity, `{owner_q}` is owned"),
            ));
        }
    }
    Ok(())
}

fn make_schema_ctx<'a>(
    current_schema: &'a str,
    aliases: &'a HashMap<String, String>,
    visible_schemas: &'a HashSet<String>,
    tables: &'a OwnershipTables,
    owner_ctx: OwnerContext<'a>,
) -> ResolveTypeCtx<'a> {
    ResolveTypeCtx {
        current_schema: Some(current_schema),
        aliases: Some(aliases),
        visible_schemas,
        decl_kinds: &tables.decl_kinds,
        entity_owners: &tables.entity_owners,
        arrow_owners: &tables.arrow_owners,
        owner_ctx,
        allow_bare_entity: false,
        finite_data_set: None,
    }
}

fn check_schema_use_dag(
    schemas: &BTreeMap<String, SchemaDecl>,
    files: &[SourceFile],
) -> LangResult<Vec<String>> {
    topo_sort_dag(
        schemas.keys().map(String::as_str),
        |name| {
            let mut nexts = Vec::with_capacity(schemas[name].uses.len());
            for u in &schemas[name].uses {
                if !schemas.contains_key(&u.target) {
                    return Err(span_err(
                        files,
                        u.span,
                        "unknown_schema",
                        format!("schema `{name}` uses unknown schema `{}`", u.target),
                    ));
                }
                nexts.push(u.target.as_str());
            }
            Ok(nexts)
        },
        |name| {
            span_err(
                files,
                schemas[name].span,
                "cyclic_schema_use",
                format!("cyclic `use` dependency involving schema `{name}`"),
            )
        },
    )
}

fn check_non_empty_meaning(
    meaning: &str,
    kind: &str,
    name: &str,
    span: Span,
    files: &[SourceFile],
) -> LangResult<()> {
    if meaning.trim().is_empty() {
        return Err(span_err(
            files,
            span,
            "empty_meaning",
            format!("{kind} `{name}` must have a non-empty `meaning` description"),
        ));
    }
    Ok(())
}

fn find_item_span(schemas: &BTreeMap<String, SchemaDecl>, qname: &str) -> Span {
    let Some((sname, iname)) = qname.split_once('.') else {
        return Span::default();
    };
    if let Some(s) = schemas.get(sname) {
        for item in &s.items {
            match item {
                SchemaItem::Entity(e) if e.name == iname => return e.span,
                SchemaItem::Arrow(a) if a.name == iname => return a.span,
                _ => {}
            }
        }
    }
    Span::default()
}

fn check_entity_decl(
    schema: &str,
    e: &EntityDecl,
    aliases: &HashMap<String, String>,
    visible: &HashSet<String>,
    tables: &OwnershipTables,
    files: &[SourceFile],
) -> LangResult<CheckedEntity> {
    let qname = format!("{schema}.{}", e.name);
    let owned_by = e.owned_by.as_ref().and_then(|own| {
        tables
            .entity_owners
            .get(&qname)
            .and_then(|o| o.clone())
            .map(|oq| (own.param_name.clone(), oq))
    });
    let owner_ctx = match &owned_by {
        Some((p, oq)) => OwnerContext::SchemaOwned {
            param: p.as_str(),
            root_entity: oq.as_str(),
        },
        None => OwnerContext::SchemaRoot {
            root_entity: qname.as_str(),
        },
    };
    let ctx = make_schema_ctx(schema, aliases, visible, tables, owner_ctx);
    let fields = check_fields(&e.fields, &ctx, files)?;
    Ok(CheckedEntity {
        qname,
        short_name: e.name.clone(),
        schema: schema.to_owned(),
        owned_by,
        meaning: e.meaning.clone(),
        fields,
        span: e.span,
    })
}

fn check_arrow_decl(
    schema: &str,
    a: &ArrowDecl,
    aliases: &HashMap<String, String>,
    visible: &HashSet<String>,
    tables: &OwnershipTables,
    files: &[SourceFile],
) -> LangResult<CheckedArrow> {
    let qname = format!("{schema}.{}", a.name);
    let owner_q = tables.arrow_owners[&qname].clone();
    let owner_ctx = OwnerContext::SchemaOwned {
        param: a.owned_by.param_name.as_str(),
        root_entity: owner_q.as_str(),
    };
    let ctx = make_schema_ctx(schema, aliases, visible, tables, owner_ctx);
    let from_q = check_arrow_endpoint(&a.from, &owner_q, &ctx, tables, files)?;
    let to_q = check_arrow_endpoint(&a.to, &owner_q, &ctx, tables, files)?;
    let fields = check_fields(&a.fields, &ctx, files)?;
    Ok(CheckedArrow {
        qname,
        short_name: a.name.clone(),
        schema: schema.to_owned(),
        owned_by: (a.owned_by.param_name.clone(), owner_q),
        from_entity: from_q,
        to_entity: to_q,
        meaning: a.meaning.clone(),
        fields,
        span: a.span,
    })
}

fn check_arrow_endpoint(
    ep: &TypeRef,
    owner_q: &str,
    ctx: &ResolveTypeCtx<'_>,
    tables: &OwnershipTables,
    files: &[SourceFile],
) -> LangResult<String> {
    let (ep_q, kind) = ctx.resolve_type_ref(ep, files)?;
    if kind != TypeDeclKind::Entity {
        return Err(span_err(
            files,
            ep.span,
            "invalid_arrow_endpoint",
            format!("arrow endpoint `{ep_q}` must be an `entity`"),
        ));
    }
    let valid = ep_q == owner_q
        || tables
            .entity_owners
            .get(&ep_q)
            .and_then(|o| o.as_ref())
            .is_some_and(|o| o == owner_q);
    if !valid {
        return Err(span_err(
            files,
            ep.span,
            "invalid_arrow_endpoint",
            format!("arrow endpoint `{ep_q}` is neither `{owner_q}` nor owned by `{owner_q}`"),
        ));
    }
    Ok(ep_q)
}

fn check_fields(
    fields: &[FieldDecl],
    ctx: &ResolveTypeCtx<'_>,
    files: &[SourceFile],
) -> LangResult<Vec<CheckedField>> {
    let mut seen = HashSet::new();
    let mut out = Vec::with_capacity(fields.len());
    for f in fields {
        reject_conclusion_injection(&f.name, "field", f.span, files)?;
        check_non_empty_meaning(&f.meaning, "field", &f.name, f.span, files)?;
        if !seen.insert(f.name.clone()) {
            return Err(span_err(
                files,
                f.span,
                "duplicate_field",
                format!("duplicate field `{}`", f.name),
            ));
        }
        let ty = resolve_type_expr(&f.ty, ctx, files)?;
        out.push(CheckedField {
            name: f.name.clone(),
            ty,
            meaning: f.meaning.clone(),
            span: f.span,
        });
    }
    Ok(out)
}

fn check_data_decl(
    schema: &str,
    d: &DataDecl,
    aliases: &HashMap<String, String>,
    visible: &HashSet<String>,
    tables: &OwnershipTables,
    files: &[SourceFile],
) -> LangResult<CheckedData> {
    let qname = format!("{schema}.{}", d.name);
    let mut seen = HashSet::new();
    let mut ctors = Vec::with_capacity(d.ctors.len());
    let ctx = make_schema_ctx(schema, aliases, visible, tables, OwnerContext::SchemaData);
    for c in &d.ctors {
        reject_conclusion_injection(&c.name, "constructor", c.span, files)?;
        check_non_empty_meaning(&c.meaning, "constructor", &c.name, c.span, files)?;
        if !seen.insert(c.name.clone()) {
            return Err(span_err(
                files,
                c.span,
                "duplicate_constructor",
                format!("duplicate constructor `{}` in data `{}`", c.name, d.name),
            ));
        }
        let mut args = Vec::with_capacity(c.args.len());
        for a in &c.args {
            args.push(resolve_type_expr(a, &ctx, files)?);
        }
        ctors.push(CheckedCtor {
            name: c.name.clone(),
            qname: format!("{qname}.{}", c.name),
            args,
            meaning: c.meaning.clone(),
            span: c.span,
        });
    }
    let is_finite = ctors.iter().all(|c| c.args.is_empty());
    Ok(CheckedData {
        qname,
        short_name: d.name.clone(),
        schema: schema.to_owned(),
        meaning: d.meaning.clone(),
        ctors,
        is_finite,
        span: d.span,
    })
}

fn check_align_decl(
    al: &AlignDecl,
    ctx: &ResolveTypeCtx<'_>,
    files: &[SourceFile],
) -> LangResult<CheckedAlign> {
    check_non_empty_meaning(&al.meaning, "align", "align", al.span, files)?;
    let (from_t, _) = ctx.resolve_type_ref(&al.from.type_ref, files)?;
    let (to_t, _) = ctx.resolve_type_ref(&al.to.type_ref, files)?;
    Ok(CheckedAlign {
        from_type: from_t,
        from_field: al.from.field.clone(),
        to_type: to_t,
        to_field: al.to.field.clone(),
        meaning: al.meaning.clone(),
        span: al.span,
    })
}

fn check_align_fields(
    schemas: &BTreeMap<String, CheckedSchema>,
    entities: &BTreeMap<String, CheckedEntity>,
    arrows: &BTreeMap<String, CheckedArrow>,
    files: &[SourceFile],
) -> LangResult<()> {
    let has_field = |qname: &str, field: &str| -> bool {
        if let Some(e) = entities.get(qname) {
            e.fields.iter().any(|f| f.name == field)
        } else if let Some(a) = arrows.get(qname) {
            a.fields.iter().any(|f| f.name == field) || field == "from" || field == "to"
        } else {
            false
        }
    };
    for s in schemas.values() {
        for al in &s.aligns {
            if !has_field(&al.from_type, &al.from_field) {
                return Err(span_err(
                    files,
                    al.span,
                    "unknown_field",
                    format!(
                        "unknown align source field `{}.{}`",
                        al.from_type, al.from_field
                    ),
                ));
            }
            if !has_field(&al.to_type, &al.to_field) {
                return Err(span_err(
                    files,
                    al.span,
                    "unknown_field",
                    format!(
                        "unknown align target field `{}.{}`",
                        al.to_type, al.to_field
                    ),
                ));
            }
        }
    }
    Ok(())
}

pub fn span_err(
    files: &[SourceFile],
    span: Span,
    code: &str,
    message: impl Into<String>,
) -> LangError {
    let mut err = LangError::invalid(code, message).with_span(span);
    if let Some(f) = files.get(span.file_id) {
        let lc = f.line_col(span.start);
        err = err.with_location(f.path.clone(), lc.line, lc.col);
    }
    err
}
