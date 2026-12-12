//! Observation DSL（`*.archmap`）正規フォーマッタ。

use crate::ast::archmap::{
    ArchMapFile, ArchMapItem, ArchMapModule, BranchDecl, BranchVal, CandidateDecl, CompleteDecl,
    FieldAssign, InterpretationDecl, OriginDecl, RemoveDecl, SnapshotDecl, SnapshotItem,
    SubjectDecl, TraceDecl, TraceEntry, UpdateDecl, ValueExpr, ValueExprKind,
};
use crate::fmt::expr::format_expr_at;
use crate::fmt::{
    format_fp_lit, format_params, format_quoted, format_rat, format_type_expr, push_doc_comments,
    push_indent,
};
use std::fmt::Write;

pub fn format_archmap_file(file: &ArchMapFile) -> String {
    let mut out = String::new();
    for (idx, m) in file.modules.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        format_archmap_module(&mut out, m);
    }
    out
}

fn format_archmap_module(out: &mut String, m: &ArchMapModule) {
    push_doc_comments(out, &m.doc_comments, 0);
    let _ = writeln!(
        out,
        "archmap {} using {} {{",
        m.name,
        m.using_schemas.join(", ")
    );
    for (idx, item) in m.items.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        match item {
            ArchMapItem::Origin(o) => format_origin(out, o),
            ArchMapItem::Snapshot(s) => format_snapshot(out, s),
            ArchMapItem::Interpretation(it) => format_interpretation(out, it),
            ArchMapItem::Trace(tr) => format_trace(out, tr),
        }
    }
    out.push_str("}\n");
}

fn format_origin(out: &mut String, o: &OriginDecl) {
    push_doc_comments(out, &o.doc_comments, 1);
    let _ = write!(
        out,
        "  origin {} {} via {}",
        o.id,
        o.mode.as_str(),
        o.kind.as_str()
    );
    if let Some(anc) = &o.anchor {
        let _ = write!(out, " @ {}", format_quoted(&anc.raw));
    }
    if let Some(note) = &o.note {
        let _ = write!(out, " note {}", format_quoted(note));
    }
    out.push_str(";\n");
}

fn format_snapshot(out: &mut String, s: &SnapshotDecl) {
    push_doc_comments(out, &s.doc_comments, 1);
    let _ = write!(out, "  snapshot {}", s.id);
    if let Some(ext) = &s.extends {
        let _ = write!(out, " extends {ext}");
    }
    let _ = writeln!(out, " by {} {{", s.by_origin);
    for (idx, item) in s.items.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        match item {
            SnapshotItem::Subject(sub) => format_subject(out, sub),
            SnapshotItem::Update(upd) => format_update(out, upd),
            SnapshotItem::Remove(rem) => format_remove(out, rem),
            SnapshotItem::Candidate(cand) => format_candidate(out, cand),
            SnapshotItem::Complete(comp) => format_complete(out, comp),
        }
    }
    out.push_str("  }\n");
}

fn format_subject(out: &mut String, sub: &SubjectDecl) {
    push_doc_comments(out, &sub.doc_comments, 2);
    let _ = write!(out, "    subject {}: {}", sub.id, sub.ty.joined());
    if let Some(owner) = &sub.owned_by {
        let _ = write!(out, " owned by {owner}");
    }
    if let Some(orig) = &sub.by_origin {
        let _ = write!(out, " by {orig}");
    }
    if let Some(anc) = &sub.anchor {
        let _ = write!(out, " @ {}", format_quoted(&anc.raw));
    }
    out.push_str(" {\n");
    for a in &sub.assigns {
        format_field_assign(out, a);
    }
    out.push_str("    }\n");
}

fn format_update(out: &mut String, upd: &UpdateDecl) {
    let _ = write!(out, "    update {}", upd.subject);
    if let Some(orig) = &upd.by_origin {
        let _ = write!(out, " by {orig}");
    }
    if let Some(anc) = &upd.anchor {
        let _ = write!(out, " @ {}", format_quoted(&anc.raw));
    }
    out.push_str(" {\n");
    for a in &upd.assigns {
        format_field_assign(out, a);
    }
    out.push_str("    }\n");
}

fn format_field_assign(out: &mut String, a: &FieldAssign) {
    push_indent(out, 3);
    let _ = write!(out, "{} = ", a.field);
    format_value_into(&a.value, out, 3);
    if let Some(orig) = &a.by_origin {
        let _ = write!(out, " by {orig}");
    }
    if let Some(anc) = &a.anchor {
        let _ = write!(out, " @ {}", format_quoted(&anc.raw));
    }
    out.push_str(";\n");
}

fn format_remove(out: &mut String, rem: &RemoveDecl) {
    match rem {
        RemoveDecl::Subject { subject, .. } => {
            let _ = writeln!(out, "    remove subject {subject};");
        }
        RemoveDecl::Field { subject, field, .. } => {
            let _ = writeln!(out, "    remove {subject}.{field};");
        }
        RemoveDecl::CandidateField {
            subject,
            field,
            by_origin,
            ..
        } => {
            let _ = write!(out, "    remove candidate {subject}.{field}");
            if let Some(orig) = by_origin {
                let _ = write!(out, " by {orig}");
            }
            out.push_str(";\n");
        }
        RemoveDecl::CandidateAlias {
            lhs,
            rhs,
            by_origin,
            ..
        } => {
            let _ = write!(out, "    remove candidate alias {lhs} == {rhs}");
            if let Some(orig) = by_origin {
                let _ = write!(out, " by {orig}");
            }
            out.push_str(";\n");
        }
        RemoveDecl::Complete {
            ty,
            filter_field,
            filter_subject,
            ..
        } => {
            let _ = write!(out, "    remove complete {}", ty.joined());
            if let (Some(f), Some(s)) = (filter_field, filter_subject) {
                let _ = write!(out, " where {f} == {s}");
            }
            out.push_str(";\n");
        }
    }
}

fn format_complete(out: &mut String, comp: &CompleteDecl) {
    let _ = write!(out, "    complete {}", comp.ty.joined());
    if let (Some(f), Some(s)) = (&comp.filter_field, &comp.filter_subject) {
        let _ = write!(out, " where {f} == {s}");
    }
    let _ = write!(out, " by {}", comp.by_origin);
    if let Some(anc) = &comp.anchor {
        let _ = write!(out, " @ {}", format_quoted(&anc.raw));
    }
    out.push_str(";\n");
}

fn format_candidate(out: &mut String, cand: &CandidateDecl) {
    match cand {
        CandidateDecl::Field {
            subject,
            field,
            value,
            by_origin,
            anchor,
            ..
        } => {
            let _ = write!(out, "    candidate {subject}.{field} = ");
            format_value_into(value, out, 2);
            let _ = write!(out, " by {by_origin}");
            if let Some(anc) = anchor {
                let _ = write!(out, " @ {}", format_quoted(&anc.raw));
            }
            out.push_str(";\n");
        }
        CandidateDecl::Alias {
            lhs,
            rhs,
            by_origin,
            anchor,
            ..
        } => {
            let _ = write!(out, "    candidate alias {lhs} == {rhs} by {by_origin}");
            if let Some(anc) = anchor {
                let _ = write!(out, " @ {}", format_quoted(&anc.raw));
            }
            out.push_str(";\n");
        }
    }
}

fn format_interpretation(out: &mut String, it: &InterpretationDecl) {
    push_doc_comments(out, &it.doc_comments, 1);
    let _ = writeln!(out, "  interpretation {} on {} {{", it.id, it.on_snapshot);
    for b in &it.branches {
        format_branch(out, b);
    }
    out.push_str("  }\n");
}

fn format_branch(out: &mut String, b: &BranchDecl) {
    let _ = write!(out, "    branch {}", b.id);
    if !b.params.is_empty() {
        let _ = write!(out, "({})", format_params(&b.params));
    }
    if let Some(w) = &b.where_expr {
        let _ = write!(out, " where {}", format_expr_at(w, 2));
    }
    let _ = write!(out, " by {}", b.by_origin);
    if let Some(anc) = &b.anchor {
        let _ = write!(out, " @ {}", format_quoted(&anc.raw));
    }
    out.push_str(" {\n");
    for a in &b.assigns {
        let _ = write!(out, "      {}.{} = ", a.subject, a.field);
        match &a.value {
            BranchVal::Value(v) => format_value_into(v, out, 3),
            BranchVal::Expr(e) => out.push_str(&format_expr_at(e, 3)),
        }
        if let Some(anc) = &a.anchor {
            let _ = write!(out, " @ {}", format_quoted(&anc.raw));
        }
        out.push_str(";\n");
    }
    out.push_str("    }\n");
}

fn format_trace(out: &mut String, tr: &TraceDecl) {
    push_doc_comments(out, &tr.doc_comments, 1);
    let types: Vec<String> = tr.on_types.iter().map(|t| t.joined()).collect();
    let _ = write!(out, "  trace {} on {}", tr.id, types.join(", "));
    if let Some(subj) = &tr.subject {
        let _ = write!(out, " subject {subj}");
    }
    let _ = write!(
        out,
        " observing {} by {}",
        format_type_expr(&tr.observing),
        tr.by_origin
    );
    if let Some(anc) = &tr.anchor {
        let _ = write!(out, " @ {}", format_quoted(&anc.raw));
    }
    out.push_str(" {\n");
    for entry in &tr.entries {
        format_trace_entry(out, entry);
    }
    out.push_str("  }\n");
}

fn format_trace_entry(out: &mut String, entry: &TraceEntry) {
    out.push_str("    [");
    for (idx, step) in entry.steps.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        out.push_str(&step.op);
        if !step.args.is_empty() {
            out.push('(');
            for (a_idx, arg) in step.args.iter().enumerate() {
                if a_idx > 0 {
                    out.push_str(", ");
                }
                format_value_into(arg, out, 2);
            }
            out.push(')');
        }
    }
    out.push_str("] => ");
    format_value_into(&entry.output, out, 2);
    out.push_str(";\n");
}

pub fn format_value_expr(v: &ValueExpr) -> String {
    let mut out = String::new();
    format_value_into(v, &mut out, 0);
    out
}

fn format_value_into(v: &ValueExpr, out: &mut String, indent: usize) {
    match &v.kind {
        ValueExprKind::Missing => out.push_str("missing"),
        ValueExprKind::Unit => out.push_str("unit"),
        ValueExprKind::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        ValueExprKind::String(s) => out.push_str(&format_quoted(s)),
        ValueExprKind::Int(n) => out.push_str(&n.to_string()),
        ValueExprKind::Rat { num, den } => out.push_str(&format_rat(num, den)),
        ValueExprKind::Fp(fp) => out.push_str(&format_fp_lit(fp)),
        ValueExprKind::SnapRef { snapshot, subject } => {
            let _ = write!(out, "@{snapshot}/{subject}");
        }
        ValueExprKind::Ident(s) => out.push_str(s),
        ValueExprKind::None => out.push_str("none"),
        ValueExprKind::Some(inner) => {
            out.push_str("some(");
            format_value_into(inner, out, indent);
            out.push(')');
        }
        ValueExprKind::Annotated { expr, ty } => {
            out.push('(');
            format_value_into(expr, out, indent);
            let _ = write!(out, " : {})", format_type_expr(ty));
        }
        ValueExprKind::Tuple(items) => {
            out.push('(');
            for (idx, it) in items.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                format_value_into(it, out, indent);
            }
            out.push(')');
        }
        ValueExprKind::List(items) => fmt_vseq(items, '[', ']', out, indent),
        ValueExprKind::Set(items) => fmt_vseq(items, '{', '}', out, indent),
        ValueExprKind::Map(entries) => {
            out.push_str("map {");
            for (idx, (k, val)) in entries.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                format_value_into(k, out, indent);
                out.push_str(" => ");
                format_value_into(val, out, indent);
            }
            out.push('}');
        }
        ValueExprKind::Ctor { path, args } => {
            out.push_str(&path.joined());
            if !args.is_empty() {
                out.push('(');
                for (idx, a) in args.iter().enumerate() {
                    if idx > 0 {
                        out.push_str(", ");
                    }
                    format_value_into(a, out, indent);
                }
                out.push(')');
            }
        }
        ValueExprKind::Fn { params, body } => {
            let _ = write!(out, "fn({}) => ", format_params(params));
            out.push_str(&format_expr_at(body, indent));
        }
    }
}

fn fmt_vseq(items: &[ValueExpr], open: char, close: char, out: &mut String, indent: usize) {
    out.push(open);
    for (idx, it) in items.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        format_value_into(it, out, indent);
    }
    out.push(close);
}
