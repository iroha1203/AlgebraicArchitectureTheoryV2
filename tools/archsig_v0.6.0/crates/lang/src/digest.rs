//! Schema Canonical Digest 計算（`definitions.md §5`）。

use crate::check::schema::{
    CheckedAlign, CheckedArrow, CheckedData, CheckedEntity, CheckedField, CheckedSchema,
    CheckedSchemaCatalog, ResolvedType,
};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fmt::Write;

/// 全スキーマの正規化テキストと SHA-256 Canonical Digest（`sha256:<hex>`）を計算する。
pub fn compute_schema_digests(catalog: &CheckedSchemaCatalog) -> BTreeMap<String, String> {
    let mut digests = BTreeMap::new();
    for name in &catalog.topo_order {
        let schema = &catalog.schemas[name];
        let canonical = render_canonical_schema(schema, catalog, &digests);
        let hash = sha256_hex(canonical.as_bytes());
        digests.insert(name.clone(), format!("sha256:{hash}"));
    }
    digests
}

/// 指定スキーマの正規化テキストを返す（コメント除去・`use` ソート・完全修飾・トップレベル種別/名前順）。
pub fn canonical_schema_text(schema_name: &str, catalog: &CheckedSchemaCatalog) -> Option<String> {
    let digests = compute_schema_digests(catalog);
    let schema = catalog.schemas.get(schema_name)?;
    let mut dep_digests = BTreeMap::new();
    for u in &schema.uses {
        if let Some(d) = digests.get(&u.target) {
            dep_digests.insert(u.target.clone(), d.clone());
        }
    }
    Some(render_canonical_schema(schema, catalog, &dep_digests))
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    let digest = hasher.finalize();
    let mut out = String::with_capacity(64);
    for byte in digest {
        let _ = write!(&mut out, "{byte:02x}");
    }
    out
}

fn render_canonical_schema(
    schema: &CheckedSchema,
    catalog: &CheckedSchemaCatalog,
    prior_digests: &BTreeMap<String, String>,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "schema {} version {} {{", schema.name, schema.version);

    let mut uses: Vec<(String, u64, String)> = schema
        .uses
        .iter()
        .map(|u| {
            let ver = catalog.schemas[&u.target].version;
            let dig = prior_digests.get(&u.target).cloned().unwrap_or_default();
            (u.target.clone(), ver, dig)
        })
        .collect();
    uses.sort();
    for (target, ver, dig) in &uses {
        let _ = writeln!(
            out,
            "  use {target} version {ver} digest \"{}\";",
            escape_str(dig)
        );
    }

    let mut entities: Vec<&CheckedEntity> = schema.entities.values().collect();
    entities.sort_by(|a, b| a.short_name.as_bytes().cmp(b.short_name.as_bytes()));
    let mut arrows: Vec<&CheckedArrow> = schema.arrows.values().collect();
    arrows.sort_by(|a, b| a.short_name.as_bytes().cmp(b.short_name.as_bytes()));
    let mut data_types: Vec<&CheckedData> = schema.data_types.values().collect();
    data_types.sort_by(|a, b| a.short_name.as_bytes().cmp(b.short_name.as_bytes()));
    let mut aligns: Vec<&CheckedAlign> = schema.aligns.iter().collect();
    aligns.sort_by(|a, b| {
        (
            a.from_type.as_bytes(),
            a.from_field.as_bytes(),
            a.to_type.as_bytes(),
            a.to_field.as_bytes(),
            a.meaning.as_bytes(),
        )
            .cmp(&(
                b.from_type.as_bytes(),
                b.from_field.as_bytes(),
                b.to_type.as_bytes(),
                b.to_field.as_bytes(),
                b.meaning.as_bytes(),
            ))
    });

    let has_items =
        !entities.is_empty() || !arrows.is_empty() || !data_types.is_empty() || !aligns.is_empty();
    if !uses.is_empty() && has_items {
        out.push('\n');
    }

    let mut first_item = true;
    for ent in entities {
        if !first_item {
            out.push('\n');
        }
        first_item = false;
        render_canonical_entity(&mut out, ent);
    }
    for arr in arrows {
        if !first_item {
            out.push('\n');
        }
        first_item = false;
        render_canonical_arrow(&mut out, arr);
    }
    for d in data_types {
        if !first_item {
            out.push('\n');
        }
        first_item = false;
        render_canonical_data(&mut out, d);
    }
    for al in aligns {
        if !first_item {
            out.push('\n');
        }
        first_item = false;
        let _ = writeln!(
            out,
            "  align {}.{} -> {}.{} \"{}\";",
            al.from_type,
            al.from_field,
            al.to_type,
            al.to_field,
            escape_str(&al.meaning)
        );
    }

    out.push_str("}\n");
    out
}

fn render_canonical_entity(out: &mut String, ent: &CheckedEntity) {
    let _ = write!(out, "  entity {}", ent.short_name);
    if let Some((param_name, owner_q)) = &ent.owned_by {
        let _ = write!(out, " owned by {param_name}: {owner_q}");
    }
    if let Some(m) = &ent.meaning {
        let _ = write!(out, " \"{}\"", escape_str(m));
    }
    out.push_str(" {\n");
    for f in &ent.fields {
        render_canonical_field(out, f);
    }
    out.push_str("  }\n");
}

fn render_canonical_arrow(out: &mut String, arr: &CheckedArrow) {
    let _ = write!(
        out,
        "  arrow {} owned by {}: {}",
        arr.short_name, arr.owned_by.0, arr.owned_by.1
    );
    if let Some(m) = &arr.meaning {
        let _ = write!(out, " \"{}\"", escape_str(m));
    }
    out.push_str(" {\n");
    let _ = writeln!(out, "    from: {};", arr.from_entity);
    let _ = writeln!(out, "    to: {};", arr.to_entity);
    for f in &arr.fields {
        render_canonical_field(out, f);
    }
    out.push_str("  }\n");
}

fn render_canonical_field(out: &mut String, f: &CheckedField) {
    let _ = writeln!(
        out,
        "    {}: {} \"{}\";",
        f.name,
        format_resolved_type(&f.ty),
        escape_str(&f.meaning)
    );
}

fn render_canonical_data(out: &mut String, d: &CheckedData) {
    let _ = write!(out, "  data {}", d.short_name);
    if let Some(m) = &d.meaning {
        let _ = write!(out, " \"{}\"", escape_str(m));
    }
    out.push_str(" {\n");
    for c in &d.ctors {
        let _ = write!(out, "    {}", c.name);
        if !c.args.is_empty() {
            let args: Vec<String> = c.args.iter().map(format_resolved_type).collect();
            let _ = write!(out, "({})", args.join(", "));
        }
        let _ = writeln!(out, " \"{}\";", escape_str(&c.meaning));
    }
    out.push_str("  }\n");
}

pub fn format_resolved_type(ty: &ResolvedType) -> String {
    match ty {
        ResolvedType::Unit => "Unit".to_owned(),
        ResolvedType::Bool => "Bool".to_owned(),
        ResolvedType::Text => "Text".to_owned(),
        ResolvedType::Z => "Z".to_owned(),
        ResolvedType::Q => "Q".to_owned(),
        ResolvedType::Fp(p) => format!("Fp({p})"),
        ResolvedType::Entity(q) | ResolvedType::Arrow(q) | ResolvedType::Data(q) => q.clone(),
        ResolvedType::Ref(q) => format!("Ref<{q}>"),
        ResolvedType::Owned { target, owner } => format!("Owned<{target}, {owner}>"),
        ResolvedType::Tuple(ts) => {
            let parts: Vec<String> = ts.iter().map(format_resolved_type).collect();
            format!("({})", parts.join(", "))
        }
        ResolvedType::List(t) => format!("List<{}>", format_resolved_type(t)),
        ResolvedType::Set(t) => format!("Set<{}>", format_resolved_type(t)),
        ResolvedType::Option(t) => format!("Option<{}>", format_resolved_type(t)),
        ResolvedType::Map(k, v) => {
            format!(
                "Map<{}, {}>",
                format_resolved_type(k),
                format_resolved_type(v)
            )
        }
        ResolvedType::Fn { params, ret } => {
            let ps: Vec<String> = params.iter().map(format_resolved_type).collect();
            format!("Fn<({}) -> {}>", ps.join(", "), format_resolved_type(ret))
        }
    }
}

pub(crate) fn escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}
