//! 呼出し出現と実引数 Evaluation の非公開索引。wire の Source 引数も同じ既出辺を持つ。
use super::result::NodeRef;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Context {
    pub request: usize,
    pub frame: Option<usize>,
    pub iteration: Option<usize>,
    pub instance: Option<usize>,
    pub case: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Frame {
    pub caller: Context,
    pub source: NodeRef,
    pub arguments: Vec<NodeRef>,
}

/// List位置とSetの意味上の要素を区別する。Setの表示ordinalをidentityにしない。
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Member {
    ListPosition(usize),
    SetElement(super::result::Scalar),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Iteration {
    pub caller: Context,
    pub source: NodeRef,
    /// In/内包では元collection Evaluation、型量化では実finite Domain。
    pub domain: NodeRef,
    pub member: Member,
    pub finite: Option<NodeRef>,
    /// 実Domainから選んだ位置とproducer。内包の旧List位置枝ではproducerを持たない。
    pub position: usize,
    pub producer: Option<NodeRef>,
}

/// 元Law族の一組。番号は格納索引だけで、identityは元Sourceと実直積member。
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Instance {
    pub caller: Context,
    pub source: NodeRef,
    pub domain: NodeRef,
    pub member: NodeRef,
}

/// Seedの型付き個別代入と、有限全域の列挙義務を区別する。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum CompletionMode {
    FiniteDomain,
    Assignment,
}
/// Domain所属の全域補完と、一つの合法代入を混同しない。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CompletionOrigin {
    Domain(NodeRef),
    Assignment,
}
/// 補完は元slot列と型付き実assignmentへ属する。索引は表示identityにしない。
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct CompletionCase {
    pub caller: Context,
    pub seed: NodeRef,
    pub origin: CompletionOrigin,
    pub member: NodeRef,
    pub values: Vec<NodeRef>,
}
