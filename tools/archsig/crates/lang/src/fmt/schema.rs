//! Schema DSL（`*.atoms`）正規フォーマッタ（宣言順および `///` を保持）。

use crate::ast::schema::{
    AlignDecl, ArrowDecl, DataDecl, EntityDecl, FieldDecl, SchemaDecl, SchemaFile, SchemaItem,
};
use crate::fmt::{format_quoted, format_type_expr, push_doc_comments};
use std::fmt::Write;

pub fn format_schema_file(file: &SchemaFile) -> String {
    let mut out = String::new();
    for (idx, schema) in file.schemas.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        format_schema_decl(&mut out, schema);
    }
    out
}

fn format_schema_decl(out: &mut String, schema: &SchemaDecl) {
    push_doc_comments(out, &schema.doc_comments, 0);
    let _ = writeln!(out, "schema {} version {} {{", schema.name, schema.version);
    for u in &schema.uses {
        match &u.alias {
            Some(a) => {
                let _ = writeln!(out, "  use {} as {a};", u.target);
            }
            None => {
                let _ = writeln!(out, "  use {};", u.target);
            }
        }
    }
    if !schema.uses.is_empty() && !schema.items.is_empty() {
        out.push('\n');
    }
    for (idx, item) in schema.items.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        match item {
            SchemaItem::Entity(e) => format_entity(out, e),
            SchemaItem::Arrow(a) => format_arrow(out, a),
            SchemaItem::Data(d) => format_data(out, d),
            SchemaItem::Align(al) => format_align(out, al),
        }
    }
    out.push_str("}\n");
}

fn format_entity(out: &mut String, ent: &EntityDecl) {
    push_doc_comments(out, &ent.doc_comments, 1);
    let _ = write!(out, "  entity {}", ent.name);
    if let Some(o) = &ent.owned_by {
        let _ = write!(out, " owned by {}: {}", o.param_name, o.owner_type.joined());
    }
    if let Some(m) = &ent.meaning {
        let _ = write!(out, " {}", format_quoted(m));
    }
    out.push_str(" {\n");
    for f in &ent.fields {
        format_field(out, f);
    }
    out.push_str("  }\n");
}

fn format_arrow(out: &mut String, arr: &ArrowDecl) {
    push_doc_comments(out, &arr.doc_comments, 1);
    let _ = write!(
        out,
        "  arrow {} owned by {}: {}",
        arr.name,
        arr.owned_by.param_name,
        arr.owned_by.owner_type.joined()
    );
    if let Some(m) = &arr.meaning {
        let _ = write!(out, " {}", format_quoted(m));
    }
    out.push_str(" {\n");
    let _ = writeln!(out, "    from: {};", arr.from.joined());
    let _ = writeln!(out, "    to: {};", arr.to.joined());
    for f in &arr.fields {
        format_field(out, f);
    }
    out.push_str("  }\n");
}

fn format_field(out: &mut String, f: &FieldDecl) {
    push_doc_comments(out, &f.doc_comments, 2);
    let _ = writeln!(
        out,
        "    {}: {} {};",
        f.name,
        format_type_expr(&f.ty),
        format_quoted(&f.meaning)
    );
}

fn format_data(out: &mut String, d: &DataDecl) {
    push_doc_comments(out, &d.doc_comments, 1);
    let _ = write!(out, "  data {}", d.name);
    if let Some(m) = &d.meaning {
        let _ = write!(out, " {}", format_quoted(m));
    }
    out.push_str(" {\n");
    for c in &d.ctors {
        push_doc_comments(out, &c.doc_comments, 2);
        let _ = write!(out, "    {}", c.name);
        if !c.args.is_empty() {
            let args: Vec<String> = c.args.iter().map(format_type_expr).collect();
            let _ = write!(out, "({})", args.join(", "));
        }
        let _ = writeln!(out, " {};", format_quoted(&c.meaning));
    }
    out.push_str("  }\n");
}

fn format_align(out: &mut String, al: &AlignDecl) {
    push_doc_comments(out, &al.doc_comments, 1);
    let _ = writeln!(
        out,
        "  align {}.{} -> {}.{} {};",
        al.from.type_ref.joined(),
        al.from.field,
        al.to.type_ref.joined(),
        al.to.field,
        format_quoted(&al.meaning)
    );
}
