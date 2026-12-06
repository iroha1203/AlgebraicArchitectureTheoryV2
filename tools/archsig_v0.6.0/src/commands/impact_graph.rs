//! `archsig impact` 用の座標空間構築・式フィールド抽出・超辺収集（AC4）。

use archsig_common::types::Type;
use archsig_input::archmap::{CheckedArchMap, Slot, Subject};
use archsig_input::input::CheckedInputs;
use archsig_input::law::CheckedLaw;
use archsig_input::law::ast::{BinOp, ExprId, ExprKind, QuantDomain, QuantSplit, UnOp};
use archsig_input::law::model::{Param, Signature};
use archsig_input::law::shigure::{ShigureCoordBinding, ShigureMemberCoordValue, ShigureOriginRef};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone, Debug)]
pub(super) struct CoordMeta {
    pub snapshot: String,
    pub subject: String,
    pub subject_ty: String,
    pub field: String,
    pub atom_id: Option<String>,
    pub origin_id: Option<String>,
    pub known: bool,
    pub stale_status: &'static str,
}

#[derive(Clone, Debug)]
pub(super) struct CoordEntry {
    pub key: String,
    pub meta: CoordMeta,
}

/// 座標文字列を辞書順の連番 `CoordId = usize` へ正規化した座標空間。
#[derive(Clone, Debug)]
pub(super) struct CoordUniverse {
    entries: Vec<CoordEntry>,
    index_by_key: HashMap<String, usize>,
}

impl CoordUniverse {
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(super) fn entries(&self) -> &[CoordEntry] {
        &self.entries
    }

    pub(super) fn key(&self, id: usize) -> &str {
        &self.entries[id].key
    }

    pub(super) fn id_of(&self, key: &str) -> Option<usize> {
        self.index_by_key.get(key).copied()
    }

    pub(super) fn get_meta(&self, key: &str) -> Option<&CoordMeta> {
        self.id_of(key).map(|id| &self.entries[id].meta)
    }

    #[cfg(test)]
    pub(super) fn from_entries_for_test(items: Vec<(String, CoordMeta)>) -> Self {
        let mut entries = Vec::with_capacity(items.len());
        let mut index_by_key = HashMap::with_capacity(items.len());
        for (key, meta) in items {
            let idx = entries.len();
            index_by_key.insert(key.clone(), idx);
            entries.push(CoordEntry { key, meta });
        }
        Self {
            entries,
            index_by_key,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct DeclMeta {
    pub name: String,
    pub kind: &'static str,
    pub reading: String,
    pub unbounded_fail_closed: bool,
}

#[derive(Clone, Debug)]
pub(super) struct LawEdge {
    pub decl_idx: usize,
    /// 昇順・重複除去済みの `CoordId` 列。
    pub coords: Vec<usize>,
}

#[derive(Clone, Debug)]
pub(super) struct Hypergraph {
    pub decls: Vec<DeclMeta>,
    pub edges: Vec<LawEdge>,
}

pub(super) fn build_coord_universe(
    archmap: &CheckedArchMap,
    atom_status: &BTreeMap<String, (&'static str, Option<String>)>,
) -> CoordUniverse {
    let mut ordered = BTreeMap::new();
    for snap in archmap.snapshots() {
        for subj in &snap.subjects {
            for fld in &subj.fields {
                let coord = format!("{}:{}:{}", snap.id, subj.id, fld.name.as_str());
                let (atom_id, origin_id, known) = match &fld.slot {
                    Slot::Known { atom, origin, .. } => {
                        (Some(atom.clone()), Some(origin.clone()), true)
                    }
                    Slot::Missing => (None, Some(subj.origin.clone()), false),
                };
                let stale_status = atom_status
                    .get(&coord)
                    .map(|(st, _)| *st)
                    .unwrap_or(if known { "matched" } else { "missing_slot" });
                ordered.insert(
                    coord,
                    CoordMeta {
                        snapshot: snap.id.clone(),
                        subject: subj.id.clone(),
                        subject_ty: subj.ty.as_str().to_owned(),
                        field: fld.name.as_str().to_owned(),
                        atom_id,
                        origin_id,
                        known,
                        stale_status,
                    },
                );
            }
        }
    }
    let mut entries = Vec::with_capacity(ordered.len());
    let mut index_by_key = HashMap::with_capacity(ordered.len());
    for (key, meta) in ordered {
        let idx = entries.len();
        index_by_key.insert(key.clone(), idx);
        entries.push(CoordEntry { key, meta });
    }
    CoordUniverse {
        entries,
        index_by_key,
    }
}

fn push_field_ref(raw: &str, out: &mut BTreeSet<(String, String)>) {
    if let Some((entity_part, _)) = raw.rsplit_once('.') {
        out.insert((entity_part.to_owned(), raw.to_owned()));
    }
}

fn is_const_int_expr(law: &CheckedLaw, mut id: ExprId) -> bool {
    let nodes = &law.program().nodes;
    loop {
        let Some(node) = nodes.get(id) else {
            return false;
        };
        match &node.kind {
            ExprKind::Int(_) => return true,
            ExprKind::Group(inner)
            | ExprKind::Unary {
                op: UnOp::Neg,
                operand: inner,
            } => id = *inner,
            _ => return false,
        }
    }
}

fn collect_expr_fields(
    law: &CheckedLaw,
    roots: &[ExprId],
    subject_decls: &BTreeSet<&str>,
) -> (BTreeSet<(String, String)>, bool) {
    let nodes = &law.program().nodes;
    let mut visited = BTreeSet::new();
    let mut stack = roots.to_vec();
    let mut out = BTreeSet::new();
    let mut unbounded = false;

    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(node) = nodes.get(id) else {
            continue;
        };
        if let Some(fld) = &node.field {
            push_field_ref(fld.as_str(), &mut out);
            if node
                .ty
                .as_ref()
                .is_some_and(|ty| classify_param_entities(ty, subject_decls).0 > 0)
            {
                unbounded = true;
            }
        }
        if let Some(lex) = &node.lexical {
            for proj in &lex.projections {
                push_field_ref(proj.name.as_str(), &mut out);
                if classify_param_entities(&proj.ty, subject_decls).0 > 0 {
                    unbounded = true;
                }
            }
        }
        match &node.kind {
            ExprKind::Let { value, body, .. } => {
                stack.push(*value);
                stack.push(*body);
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                stack.push(*cond);
                stack.push(*then_branch);
                stack.push(*else_branch);
            }
            ExprKind::Match { scrutinee, arms } => {
                unbounded = true;
                stack.push(*scrutinee);
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            ExprKind::Quant { split, .. } => {
                unbounded = true;
                match split {
                    QuantSplit::Fixed { domain, body } => {
                        if let QuantDomain::In(e) = domain {
                            stack.push(*e);
                        }
                        stack.push(*body);
                    }
                    QuantSplit::Candidates(cands) => {
                        for (dom, body) in cands {
                            if let QuantDomain::In(e) = dom {
                                stack.push(*e);
                            }
                            stack.push(*body);
                        }
                    }
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                if *op == BinOp::Mul
                    && !is_const_int_expr(law, *lhs)
                    && !is_const_int_expr(law, *rhs)
                {
                    unbounded = true;
                }
                stack.push(*lhs);
                stack.push(*rhs);
            }
            ExprKind::Field { base, .. } => {
                let single_var_base = nodes.get(*base).is_some_and(
                    |b| matches!(&b.kind, ExprKind::Dotted(parts) if parts.len() == 1),
                );
                if !single_var_base {
                    unbounded = true;
                }
                stack.push(*base);
            }
            ExprKind::Index { base, .. } | ExprKind::Family { owner: base, .. } => {
                unbounded = true;
                stack.push(*base);
            }
            ExprKind::Unary { operand, .. }
            | ExprKind::Group(operand)
            | ExprKind::Some(operand)
            | ExprKind::Fn { body: operand, .. } => {
                stack.push(*operand);
            }
            ExprKind::Call { callee, args } => {
                stack.push(*callee);
                stack.extend(args.iter().copied());
            }
            ExprKind::With { base, updates } => {
                unbounded = true;
                stack.push(*base);
                for (_, e) in updates {
                    stack.push(*e);
                }
            }
            ExprKind::Tuple(items)
            | ExprKind::ListLit { items, .. }
            | ExprKind::SetLit { items, .. } => {
                stack.extend(items.iter().copied());
            }
            ExprKind::Comprehension {
                elem,
                domain,
                filter,
                ..
            } => {
                unbounded = true;
                stack.push(*elem);
                stack.push(*domain);
                if let Some(f) = filter {
                    stack.push(*f);
                }
            }
            ExprKind::Dotted(_)
            | ExprKind::ThenOp
            | ExprKind::Int(_)
            | ExprKind::Str(_)
            | ExprKind::Bool(_)
            | ExprKind::Unit
            | ExprKind::None(_) => {}
        }
    }
    (out, unbounded)
}

fn decl_params(sig: &Signature) -> &[Param] {
    match sig {
        Signature::Entity { params, .. }
        | Signature::Arrow { params, .. }
        | Signature::Correspondence { params, .. }
        | Signature::View { params, .. }
        | Signature::Law { params, .. }
        | Signature::Local { params, .. }
        | Signature::Change { params, .. }
        | Signature::Relation { params, .. } => params,
        Signature::Data { .. } => &[],
    }
}

fn classify_param_entities(ty: &Type, entity_decls: &BTreeSet<&str>) -> (usize, bool) {
    match ty {
        Type::Ref(n) | Type::Owned(n, _) => {
            if entity_decls.contains(n.as_str()) {
                (1, false)
            } else {
                (0, false)
            }
        }
        Type::Tuple(items) | Type::Term(items, _) => {
            let mut count = 0usize;
            for item in items {
                count += classify_param_entities(item, entity_decls).0;
            }
            (count, count > 0)
        }
        Type::List(inner) | Type::Set(inner) | Type::Option(inner) => {
            let (c, _) = classify_param_entities(inner, entity_decls);
            (c, c > 0)
        }
        Type::Map(k, v) => {
            let c = classify_param_entities(k, entity_decls).0
                + classify_param_entities(v, entity_decls).0;
            (c, c > 0)
        }
        Type::Unit
        | Type::Bool
        | Type::Z
        | Type::Q
        | Type::Text
        | Type::Fp(_)
        | Type::Data(_)
        | Type::Path(_, _) => (0, false),
    }
}

fn collect_shigure_assignment_coords<'a>(
    origins: &[ShigureOriginRef],
    candidate_coord_names: impl Iterator<Item = &'a str>,
    member_values: impl Iterator<Item = &'a ShigureMemberCoordValue>,
    coord_universe: &CoordUniverse,
) -> Vec<usize> {
    let mut coords = Vec::new();
    for orig in origins {
        let oid = match orig {
            ShigureOriginRef::Explicit { id, .. } | ShigureOriginRef::ArchMap { id, .. } => {
                id.as_str()
            }
        };
        for (cid, entry) in coord_universe.entries().iter().enumerate() {
            if entry.meta.origin_id.as_deref() == Some(oid) {
                coords.push(cid);
            }
        }
    }
    for mval in member_values {
        match mval {
            ShigureMemberCoordValue::ObservedField { entity, field, .. } => {
                let suffix = format!(".{field}");
                for (cid, entry) in coord_universe.entries().iter().enumerate() {
                    if entry.meta.subject_ty == *entity
                        && (entry.meta.field == *field || entry.meta.field.ends_with(&suffix))
                    {
                        coords.push(cid);
                    }
                }
            }
            ShigureMemberCoordValue::ObservedSubjectField(obs) => {
                let prefix = format!("{}:{}:", obs.snapshot, obs.subject);
                let suffix = format!(".{}", obs.field);
                for (cid, entry) in coord_universe.entries().iter().enumerate() {
                    if entry.key.starts_with(&prefix)
                        && (entry.meta.field == obs.field || entry.meta.field.ends_with(&suffix))
                    {
                        coords.push(cid);
                    }
                }
            }
            ShigureMemberCoordValue::Literal(_) | ShigureMemberCoordValue::Missing => {}
        }
    }
    for cname in candidate_coord_names {
        let suffix = format!(".{cname}");
        for (cid, entry) in coord_universe.entries().iter().enumerate() {
            if entry.meta.field == cname || entry.meta.field.ends_with(&suffix) {
                coords.push(cid);
            }
        }
    }
    coords.sort_unstable();
    coords.dedup();
    coords
}

pub(super) fn collect_law_hyperedges(
    checked: &CheckedInputs,
    coord_universe: &CoordUniverse,
) -> Hypergraph {
    let law = checked.law();
    let archmap = checked.archmap();

    let mut subject_decls: BTreeSet<&str> = checked
        .definitions()
        .declarations()
        .iter()
        .filter_map(|(name, decl)| {
            matches!(decl.signature.kind(), "entity" | "arrow" | "correspondence")
                .then_some(name.as_str())
        })
        .collect();
    subject_decls.extend(law.declarations().iter().filter_map(|(name, decl)| {
        matches!(
            decl.signature,
            Signature::Entity { .. } | Signature::Arrow { .. } | Signature::Correspondence { .. }
        )
        .then_some(name.as_str())
    }));

    let mut direct_fields: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();
    let mut unbounded_map: BTreeMap<String, bool> = BTreeMap::new();
    for (name, decl) in law.declarations() {
        let mut roots = Vec::new();
        match &decl.signature {
            Signature::View { body, .. } => roots.push(*body),
            Signature::Law { guard, body, .. } | Signature::Change { guard, body, .. } => {
                if let Some(g) = guard {
                    roots.push(*g);
                }
                roots.push(*body);
            }
            Signature::Local { guard, reads, .. } => {
                if let Some(g) = guard {
                    roots.push(*g);
                }
                roots.extend(reads.iter().copied());
            }
            Signature::Relation {
                guard, left, right, ..
            } => {
                if let Some(g) = guard {
                    roots.push(*g);
                }
                roots.push(*left);
                roots.push(*right);
            }
            _ => {}
        }
        let (fields, unbounded) = collect_expr_fields(law, &roots, &subject_decls);
        direct_fields.insert(name.clone(), fields);
        unbounded_map.insert(name.clone(), unbounded);
    }

    let mut closure_fields = direct_fields;
    loop {
        let mut changed = false;
        for info in law.infos() {
            let mut merged = closure_fields.get(&info.name).cloned().unwrap_or_default();
            let mut is_unb = *unbounded_map.get(&info.name).unwrap_or(&false);
            let before_len = merged.len();
            let before_unb = is_unb;
            for dep in &info.dependencies {
                if let Some(df) = closure_fields.get(dep) {
                    merged.extend(df.iter().cloned());
                }
                if *unbounded_map.get(dep).unwrap_or(&false) {
                    is_unb = true;
                }
            }
            if merged.len() > before_len || is_unb != before_unb {
                closure_fields.insert(info.name.clone(), merged);
                unbounded_map.insert(info.name.clone(), is_unb);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // snapshot ごとの型別 subject 索引と再利用バッファで超辺収集時の文字列確保を抑える。
    let subjects_by_snap_ty: Vec<HashMap<&str, Vec<&Subject>>> = archmap
        .snapshots()
        .iter()
        .map(|snap| {
            let mut by_ty: HashMap<&str, Vec<&Subject>> = HashMap::new();
            for subj in &snap.subjects {
                by_ty.entry(subj.ty.as_str()).or_default().push(subj);
            }
            by_ty
        })
        .collect();
    let mut key_buf = String::with_capacity(96);

    let mut decls = Vec::new();
    let mut edges = Vec::new();
    for info in law.infos() {
        if !matches!(info.kind, "law" | "view" | "local" | "change" | "relation") {
            continue;
        }
        let reading = info
            .name
            .rsplit_once('.')
            .map_or_else(|| info.name.clone(), |(r, _)| r.to_owned());
        let fields = closure_fields.get(&info.name);
        let is_unbounded = *unbounded_map.get(&info.name).unwrap_or(&false);
        let (entity_param_count, has_compound_entity_param) = law
            .declarations()
            .get(&info.name)
            .map(|decl| {
                decl_params(&decl.signature)
                    .iter()
                    .fold((0usize, false), |(c, comp), p| {
                        let (pc, pcomp) = classify_param_entities(&p.ty, &subject_decls);
                        (c + pc, comp || pcomp)
                    })
            })
            .unwrap_or((0, false));
        let fail_closed = is_unbounded || has_compound_entity_param;
        let decl_idx = decls.len();
        decls.push(DeclMeta {
            name: info.name.clone(),
            kind: info.kind,
            reading,
            unbounded_fail_closed: fail_closed,
        });

        let Some(fields) = fields.filter(|f| !f.is_empty()) else {
            edges.push(LawEdge {
                decl_idx,
                coords: Vec::new(),
            });
            continue;
        };

        let distinct_entities: BTreeSet<&str> =
            fields.iter().map(|(ent, _)| ent.as_str()).collect();
        let single_subject_scoped =
            distinct_entities.len() == 1 && entity_param_count <= 1 && !fail_closed;

        let mut emitted = false;
        for (snap_idx, snap) in archmap.snapshots().iter().enumerate() {
            if single_subject_scoped {
                let target_ent = *distinct_entities.iter().next().expect("1 entity");
                let Some(subjs) = subjects_by_snap_ty[snap_idx].get(target_ent) else {
                    continue;
                };
                for subj in subjs {
                    let mut coords = Vec::with_capacity(fields.len());
                    for (_, fld_full) in fields {
                        key_buf.clear();
                        key_buf.push_str(&snap.id);
                        key_buf.push(':');
                        key_buf.push_str(&subj.id);
                        key_buf.push(':');
                        key_buf.push_str(fld_full);
                        if let Some(cid) = coord_universe.id_of(&key_buf) {
                            coords.push(cid);
                        }
                    }
                    if !coords.is_empty() {
                        coords.sort_unstable();
                        coords.dedup();
                        emitted = true;
                        edges.push(LawEdge { decl_idx, coords });
                    }
                }
            } else {
                let mut coords = Vec::new();
                for (ent, fld_full) in fields {
                    let Some(subjs) = subjects_by_snap_ty[snap_idx].get(ent.as_str()) else {
                        continue;
                    };
                    for subj in subjs {
                        key_buf.clear();
                        key_buf.push_str(&snap.id);
                        key_buf.push(':');
                        key_buf.push_str(&subj.id);
                        key_buf.push(':');
                        key_buf.push_str(fld_full);
                        if let Some(cid) = coord_universe.id_of(&key_buf) {
                            coords.push(cid);
                        }
                    }
                }
                if !coords.is_empty() {
                    coords.sort_unstable();
                    coords.dedup();
                    emitted = true;
                    edges.push(LawEdge { decl_idx, coords });
                }
            }
        }
        if !emitted && fail_closed {
            edges.push(LawEdge {
                decl_idx,
                coords: Vec::new(),
            });
        }
    }

    collect_shigure_edges(law, coord_universe, &mut decls, &mut edges);
    Hypergraph { decls, edges }
}

fn collect_shigure_edges(
    law: &CheckedLaw,
    coord_universe: &CoordUniverse,
    decls: &mut Vec<DeclMeta>,
    edges: &mut Vec<LawEdge>,
) {
    let shig = law.shigure();
    let mut pres_coords: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (pname, pres) in &shig.presentations {
        let mut entity_fields: BTreeSet<(String, String)> = BTreeSet::new();
        let mut all_c = Vec::new();
        for ph in &pres.phases {
            for c in &ph.coords {
                match &c.binding {
                    ShigureCoordBinding::Symbolic => {}
                    ShigureCoordBinding::ObservedField { entity, field, .. } => {
                        let field_full = if field.starts_with(&format!("{entity}.")) {
                            field.clone()
                        } else {
                            format!("{entity}.{field}")
                        };
                        entity_fields.insert((entity.clone(), field_full));
                    }
                    ShigureCoordBinding::ObservedSubjectField(obs) => {
                        let prefix = format!("{}:{}:", obs.snapshot, obs.subject);
                        let suffix = format!(".{}", obs.field);
                        for (cid, entry) in coord_universe.entries().iter().enumerate() {
                            if entry.key.starts_with(&prefix)
                                && (entry.meta.field == obs.field
                                    || entry.meta.field.ends_with(&suffix))
                            {
                                all_c.push(cid);
                            }
                        }
                    }
                }
            }
        }
        for (ent, fld) in entity_fields {
            let suffix = format!(".{fld}");
            for (cid, entry) in coord_universe.entries().iter().enumerate() {
                if entry.meta.subject_ty == ent
                    && (entry.meta.field == fld || entry.meta.field.ends_with(&suffix))
                {
                    all_c.push(cid);
                }
            }
        }
        all_c.sort_unstable();
        all_c.dedup();
        pres_coords.insert(pname.clone(), all_c.clone());
        let decl_idx = decls.len();
        decls.push(DeclMeta {
            name: pname.clone(),
            kind: "shigure_presentation",
            reading: pres.reading.clone(),
            unbounded_fail_closed: false,
        });
        edges.push(LawEdge {
            decl_idx,
            coords: all_c,
        });
    }
    for (cname, cmp) in &shig.comparisons {
        let mut coords = pres_coords.get(&cmp.before).cloned().unwrap_or_default();
        if let Some(ac) = pres_coords.get(&cmp.after) {
            coords.extend_from_slice(ac);
        }
        coords.sort_unstable();
        coords.dedup();
        let decl_idx = decls.len();
        decls.push(DeclMeta {
            name: cname.clone(),
            kind: "shigure_comparison",
            reading: cmp.reading.clone(),
            unbounded_fail_closed: false,
        });
        edges.push(LawEdge { decl_idx, coords });
    }
    for (tname, task) in &shig.tasks {
        let mut coords = Vec::new();
        if let Some(cmp) = shig.comparisons.get(&task.comparison) {
            if let Some(bc) = pres_coords.get(&cmp.before) {
                coords.extend_from_slice(bc);
            }
            if let Some(ac) = pres_coords.get(&cmp.after) {
                coords.extend_from_slice(ac);
            }
        }
        coords.sort_unstable();
        coords.dedup();
        let decl_idx = decls.len();
        decls.push(DeclMeta {
            name: tname.clone(),
            kind: "shigure_task",
            reading: task.reading.clone(),
            unbounded_fail_closed: false,
        });
        edges.push(LawEdge { decl_idx, coords });
    }
    for (rname, rtask) in &shig.revision_tasks {
        let cand_names = rtask
            .coords
            .iter()
            .map(|c| c.id.as_str())
            .chain(rtask.before.assignments.iter().map(|(k, _)| k.as_str()))
            .chain(rtask.after.assignments.iter().map(|(k, _)| k.as_str()));
        let mvals = rtask
            .before
            .assignments
            .iter()
            .chain(rtask.after.assignments.iter())
            .map(|(_, v)| v);
        let coords =
            collect_shigure_assignment_coords(&rtask.origins, cand_names, mvals, coord_universe);
        let decl_idx = decls.len();
        decls.push(DeclMeta {
            name: rname.clone(),
            kind: "shigure_revision",
            reading: rtask.reading.clone(),
            unbounded_fail_closed: coords.is_empty(),
        });
        edges.push(LawEdge { decl_idx, coords });
    }
    for (mname, mtask) in &shig.multisource_tasks {
        let mut origins = mtask.origins.clone();
        for src in &mtask.sources {
            origins.push(src.origin.clone());
        }
        if let Some(sg) = &mtask.support_goal {
            for cand in &sg.candidates {
                origins.push(cand.origin.clone());
            }
        }
        let mvals = mtask
            .sources
            .iter()
            .flat_map(|s| s.assignments.iter().chain(s.forbidden_values.iter()))
            .map(|(_, v)| v);
        let coords = collect_shigure_assignment_coords(
            &origins,
            mtask.coords.iter().map(|c| c.id.as_str()),
            mvals,
            coord_universe,
        );
        let decl_idx = decls.len();
        decls.push(DeclMeta {
            name: mname.clone(),
            kind: "shigure_multisource",
            reading: mtask.reading.clone(),
            unbounded_fail_closed: coords.is_empty(),
        });
        edges.push(LawEdge { decl_idx, coords });
    }

    let push_fail_closed = |decls: &mut Vec<DeclMeta>,
                            edges: &mut Vec<LawEdge>,
                            name: &str,
                            kind: &'static str,
                            reading: &str| {
        let decl_idx = decls.len();
        decls.push(DeclMeta {
            name: name.to_owned(),
            kind,
            reading: reading.to_owned(),
            unbounded_fail_closed: true,
        });
        edges.push(LawEdge {
            decl_idx,
            coords: Vec::new(),
        });
    };
    for (n, d) in &shig.diagrams {
        push_fail_closed(decls, edges, n, "shigure_diagram", &d.reading);
    }
    for (n, p) in &shig.paths {
        push_fail_closed(decls, edges, n, "shigure_path", &p.reading);
    }
    for (n, t) in &shig.transfers {
        push_fail_closed(decls, edges, n, "shigure_transfer", &t.reading);
    }
    for (n, f) in &shig.families {
        push_fail_closed(decls, edges, n, "shigure_family", &f.reading);
    }
    for (n, r) in &shig.robustness_tasks {
        push_fail_closed(decls, edges, n, "shigure_robustness", &r.reading);
    }
    for (n, c) in &shig.chevalley_tasks {
        push_fail_closed(decls, edges, n, "shigure_chevalley", &c.reading);
    }
    for (n, o) in &shig.observation_tasks {
        push_fail_closed(decls, edges, n, "shigure_observations", &o.reading);
    }
    for (n, l) in &shig.lift_tasks {
        push_fail_closed(decls, edges, n, "shigure_lift", &l.reading);
    }
    for (n, a) in &shig.artin_tasks {
        push_fail_closed(decls, edges, n, "shigure_artin", &a.reading);
    }
    for (n, d) in &shig.diagnostics_tasks {
        push_fail_closed(decls, edges, n, "shigure_diagnostics", &d.reading);
    }
    for (n, a) in &shig.atlas_tasks {
        push_fail_closed(decls, edges, n, "shigure_atlas", &a.reading);
    }
    for (n, o) in &shig.occurrence_tasks {
        push_fail_closed(decls, edges, n, "shigure_occurrence", &o.reading);
    }
    for (n, p) in &shig.partial_tasks {
        push_fail_closed(decls, edges, n, "shigure_partial", &p.reading);
    }
    for (n, r) in &shig.repair_obs_tasks {
        push_fail_closed(decls, edges, n, "shigure_repair_obs", &r.reading);
    }
    for (n, m) in &shig.migration_plan_tasks {
        push_fail_closed(decls, edges, n, "shigure_migration_plan", &m.reading);
    }
    for (n, v) in &shig.visibility_tasks {
        push_fail_closed(decls, edges, n, "shigure_visibility", &v.reading);
    }
    for (n, s) in &shig.safe_scheme_tasks {
        push_fail_closed(decls, edges, n, "shigure_safe_scheme", &s.reading);
    }
    for (n, m) in &shig.multi_lift_tasks {
        push_fail_closed(decls, edges, n, "shigure_multi_lift", &m.reading);
    }
    for (n, o) in &shig.open_repair_tasks {
        push_fail_closed(decls, edges, n, "shigure_open_repair", &o.reading);
    }
    for (n, h) in &shig.hankel_realization_tasks {
        push_fail_closed(decls, edges, n, "shigure_hankel_realization", &h.reading);
    }
    for (n, i) in &shig.integer_obstruction_tasks {
        push_fail_closed(decls, edges, n, "shigure_integer_obstruction", &i.reading);
    }
}
