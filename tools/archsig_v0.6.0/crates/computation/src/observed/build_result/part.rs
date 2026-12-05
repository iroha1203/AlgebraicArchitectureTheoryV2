//! `Builder` が生成する単一ノード表現 `Part` と、型付き射影・wire 生成。

use super::module_map_wire::ModuleMapWire;
use super::scalar_index::same_scalar_wire;
use crate::observed::projection::ProjectionStep;
use crate::observed::result::{
    EvidenceKind, Judgment, NodeRef, NodeType, Reason, Scalar, Scope, Support,
};
use archsig_common::{canonical::Json, types::Type};

#[derive(Clone, Debug)]
pub(in crate::observed) struct Part {
    pub(in crate::observed) ty: NodeType,
    pub(in crate::observed) construction: &'static str,
    // Canonical Scalar is the typed source of truth. Path additionally retains
    // its existing typed-Ref display; JSON-only parts retain their record.
    // Compact ModuleMapWire defers dense matrix JSON until wire() is needed.
    pub(super) wire: Option<Json>,
    pub(super) module_map: Option<Box<ModuleMapWire>>,
    pub(in crate::observed) arguments: Vec<NodeRef>,
    pub(in crate::observed) support: Support,
    pub(in crate::observed) scope: Scope,
    pub(in crate::observed) reasons: Vec<Reason>,
    pub(in crate::observed) judgment: Option<Judgment>,
    pub(in crate::observed) evidence: Vec<NodeRef>,
    pub(in crate::observed) scalar: Option<Scalar>,
    pub(in crate::observed) domain_type: Option<Type>,
}

impl PartialEq for Part {
    fn eq(&self, other: &Self) -> bool {
        self.ty == other.ty
            && self.construction == other.construction
            && self.arguments == other.arguments
            && self.support == other.support
            && self.scope == other.scope
            && self.reasons == other.reasons
            && self.judgment == other.judgment
            && self.evidence == other.evidence
            && self.scalar == other.scalar
            && self.domain_type == other.domain_type
            && match (&self.module_map, &other.module_map) {
                (Some(a), Some(b)) => a == b,
                (None, None) => {
                    self.wire == other.wire
                        && match (&self.scalar, &other.scalar, &self.wire, &other.wire) {
                            (Some(a), Some(b), None, None) => same_scalar_wire(a, b),
                            _ => true,
                        }
                }
                (Some(a), None) => other.wire.as_ref().is_some_and(|w| a.to_wire() == *w),
                (None, Some(b)) => self.wire.as_ref().is_some_and(|w| *w == b.to_wire()),
            }
    }
}
impl Eq for Part {}

impl Part {
    pub(in crate::observed) fn project(&self, path: &[ProjectionStep]) -> Option<(NodeRef, usize)> {
        use ProjectionStep as P;
        if let Some(mm) = &self.module_map {
            let reference = match path {
                [P::Field(field), ..] if field == "source" => (mm.source, 1),
                [P::Field(field), ..] if field == "target" => (mm.target, 1),
                [P::Field(field), P::Index(col), P::Index(row), ..] if field == "columns" => {
                    let c = usize::try_from(*col).ok()?;
                    let r = usize::try_from(*row).ok()?;
                    if c >= mm.cols() || r >= mm.rows() {
                        return None;
                    }
                    (mm.get(c, r), 3)
                }
                _ => return None,
            };
            return self.arguments.contains(&reference.0).then_some(reference);
        }
        let mut value = self.wire_ref()?;
        for (index, step) in path.iter().enumerate() {
            value = match (value, step) {
                (Json::Obj(fields), P::Field(field)) => fields.get(field)?,
                (Json::Arr(items), P::Index(at)) => items.get(usize::try_from(*at).ok()?)?,
                _ => return None,
            };
            if let Some(at) = value.exact_node_reference() {
                let reference = NodeRef(at);
                return self
                    .arguments
                    .contains(&reference)
                    .then_some((reference, index + 1));
            }
        }
        None
    }

    /// native recordが既出辺として保持する参照。入力や検査器をJSON化して復元しない。
    pub(in crate::observed) fn reference(&self, field: &str) -> Option<NodeRef> {
        if let Some(mm) = &self.module_map {
            let reference = match field {
                "source" => mm.source,
                "target" => mm.target,
                _ => return None,
            };
            return self.arguments.contains(&reference).then_some(reference);
        }
        let Json::Obj(fields) = self.wire_ref()? else {
            return None;
        };
        let reference = NodeRef(fields.get(field)?.exact_node_reference()?);
        self.arguments.contains(&reference).then_some(reference)
    }

    pub(in crate::observed) fn module_map(&self) -> Option<&ModuleMapWire> {
        self.module_map.as_deref()
    }

    pub(in crate::observed) fn wire(&self) -> Json {
        if let Some(mm) = &self.module_map {
            return mm.to_wire();
        }
        match (&self.scalar, &self.wire) {
            (Some(scalar), None) => scalar.wire(),
            (_, Some(wire)) => wire.clone(),
            _ => unreachable!(
                "Builder が作る Part は canonical Scalar / JSON / typed Path / ModuleMap 表示のいずれかを保持する"
            ),
        }
    }

    pub(in crate::observed) fn wire_ref(&self) -> Option<&Json> {
        self.wire.as_ref()
    }

    pub(in crate::observed) fn wire_mut(&mut self) -> Option<&mut Json> {
        self.wire.as_mut()
    }

    pub(in crate::observed) fn evidence_kind(&self) -> Option<EvidenceKind> {
        self.wire_ref().and_then(EvidenceKind::from_wire)
    }
}
