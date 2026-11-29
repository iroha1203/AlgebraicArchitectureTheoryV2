//! 検査済み ArchMap のデータ型。原始値・欠測・参照・由来を保持する。

use super::value::Value;
use crate::definition::model::Binding;
use archsig_common::canonical::Json;
use archsig_common::issue::Issue;
use archsig_common::types::Type;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Observed,
    Proposed,
    Specification,
}

impl Mode {
    pub fn wire(self) -> &'static str {
        match self {
            Mode::Observed => "observed",
            Mode::Proposed => "proposed",
            Mode::Specification => "specification",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Source {
    pub id: String,
    pub uri: String,
    pub revision: String,
    pub digest: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceLocation {
    pub source: String,
    pub path: String,
    pub span: Option<(u64, u64)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OriginKind {
    StaticAnalysis,
    RuntimeObservation,
    LlmCandidate,
    HumanAdopted,
}

impl OriginKind {
    pub fn wire(self) -> &'static str {
        match self {
            OriginKind::StaticAnalysis => "static_analysis",
            OriginKind::RuntimeObservation => "runtime_observation",
            OriginKind::LlmCandidate => "llm_candidate",
            OriginKind::HumanAdopted => "human_adopted",
        }
    }

    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "static_analysis" => Some(OriginKind::StaticAnalysis),
            "runtime_observation" => Some(OriginKind::RuntimeObservation),
            "llm_candidate" => Some(OriginKind::LlmCandidate),
            "human_adopted" => Some(OriginKind::HumanAdopted),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Origin {
    pub id: String,
    pub mode: Mode,
    pub method: String,
    pub kind: Option<OriginKind>,
    pub locations: Vec<SourceLocation>,
    pub note: Option<String>,
}

/// subject の一つの field の slot。Atom がなければ欠測で、identity と型を保持する。
#[derive(Debug, PartialEq)]
pub enum Slot {
    Known {
        atom: String,
        origin: String,
        value: Value,
        pointer: String,
    },
    Missing,
}

#[derive(Debug, PartialEq)]
pub struct Field {
    /// field の完全名。
    pub name: archsig_common::names::QualifiedName,
    pub ty: Type,
    pub slot: Slot,
}

/// 原始観測の位置。共有先への変更をCOWで分離し、比較は4欄の値を使う。
#[derive(Clone, PartialEq, Eq)]
pub struct Fact(std::sync::Arc<FactData>);

/// Factの値。fieldだけを持つものはslot、atomも持つものは既知のfield Atom。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FactData {
    pub snapshot: String,
    pub subject: String,
    pub field: Option<archsig_common::names::QualifiedName>,
    pub atom: Option<String>,
}
impl Ord for Fact {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // 同じ不変payloadは同値。別allocationの値は従来の4欄順で比較する。
        if std::sync::Arc::ptr_eq(&self.0, &other.0) {
            std::cmp::Ordering::Equal
        } else {
            self.0.as_ref().cmp(other.0.as_ref())
        }
    }
}
impl PartialOrd for Fact {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl From<FactData> for Fact {
    fn from(data: FactData) -> Self {
        Self(std::sync::Arc::new(data))
    }
}
impl std::ops::Deref for Fact {
    type Target = FactData;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
impl std::ops::DerefMut for Fact {
    fn deref_mut(&mut self) -> &mut Self::Target {
        std::sync::Arc::make_mut(&mut self.0)
    }
}
impl std::fmt::Debug for Fact {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Fact")
            .field("snapshot", &self.snapshot)
            .field("subject", &self.subject)
            .field("field", &self.field)
            .field("atom", &self.atom)
            .finish()
    }
}
impl Fact {
    /// 消費する値を取り出す。一意なら移動し、共有先があればその値を複製する。
    pub fn into_data(self) -> FactData {
        std::sync::Arc::unwrap_or_clone(self.0)
    }
    pub fn wire(&self) -> Json {
        let mut f = archsig_common::canonical::JsonObject::from([
            ("snapshot".into(), Json::str(&self.snapshot)),
            ("subject".into(), Json::str(&self.subject)),
        ]);
        if let Some(s) = &self.field {
            f.insert("field".into(), Json::str(s));
        }
        if let Some(s) = &self.atom {
            f.insert("atom".into(), Json::str(s));
        }
        Json::Obj(f)
    }
}

#[derive(Debug, PartialEq)]
pub struct Subject {
    pub snapshot: String,
    pub id: String,
    /// 宣言の完全名。
    pub ty: archsig_common::names::QualifiedName,
    pub origin: String,
    /// 宣言順(括弧内、body の順)の全 field。
    pub fields: Vec<Field>,
    pub pointer: String,
}

#[derive(Debug, PartialEq)]
pub struct Snapshot {
    pub id: String,
    pub origin: String,
    pub subjects: Vec<Subject>,
}

/// 検査を通った ArchMap。`check_archmap` / controlled版で構築し、共有参照で読み取る。
///
/// ```compile_fail,E0616
/// fn alter(map: &mut archsig_input::archmap::CheckedArchMap) { map.bytes_digest.clear(); }
/// ```
/// ```compile_fail,E0616
/// fn alter(map: &mut archsig_input::archmap::CheckedArchMap) { map.model_digest.clear(); }
/// ```
/// ```compile_fail,E0596
/// fn alter(map: &mut archsig_input::archmap::CheckedArchMap) { map.vocabularies().clear(); }
/// ```
/// ```compile_fail,E0596
/// fn alter(map: &mut archsig_input::archmap::CheckedArchMap) { map.sources().first_mut(); }
/// ```
/// ```compile_fail,E0596
/// fn alter(map: &mut archsig_input::archmap::CheckedArchMap) { map.origins().first_mut(); }
/// ```
/// ```compile_fail,E0596
/// fn alter(map: &mut archsig_input::archmap::CheckedArchMap) { map.snapshots().first_mut(); }
/// ```
/// ```compile_fail,E0451
/// use archsig_input::archmap::CheckedArchMap;
/// let forged = CheckedArchMap {
///     bytes_digest: String::new(), model_digest: String::new(),
///     vocabularies: Default::default(), sources: vec![], origins: vec![], snapshots: vec![], candidates: Default::default(),
/// };
/// ```
#[derive(Debug)]
pub struct CheckedArchMap {
    pub(crate) bytes_digest: String,
    pub(crate) model_digest: String,
    pub(crate) vocabularies: BTreeMap<String, Binding>,
    pub(crate) sources: Vec<Source>,
    pub(crate) origins: Vec<Origin>,
    pub(crate) snapshots: Vec<Snapshot>,
    pub(crate) candidates: BTreeMap<String, Vec<super::candidates::CandidateAtom>>,
}
impl CheckedArchMap {
    pub fn bytes_digest(&self) -> &str {
        &self.bytes_digest
    }
    pub fn model_digest(&self) -> &str {
        &self.model_digest
    }
    pub fn vocabularies(&self) -> &BTreeMap<String, Binding> {
        &self.vocabularies
    }
    pub fn sources(&self) -> &[Source] {
        &self.sources
    }
    pub fn origins(&self) -> &[Origin] {
        &self.origins
    }
    pub fn snapshots(&self) -> &[Snapshot] {
        &self.snapshots
    }
    pub fn candidates(&self, snapshot: &str) -> &[super::candidates::CandidateAtom] {
        self.candidates.get(snapshot).map_or(&[], Vec::as_slice)
    }
    pub fn all_candidates(&self) -> &BTreeMap<String, Vec<super::candidates::CandidateAtom>> {
        &self.candidates
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArchMapFailure {
    pub issue: Issue,
    pub bytes_digest: String,
}

#[cfg(test)]
mod fact_tests;
