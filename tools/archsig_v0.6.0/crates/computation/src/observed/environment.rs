//! 不変の原始観測表からの参照・slot 読取りと、生成 leaf の元入力照合。
use super::result::Support;
use super::{
    data, numeric, quantifier,
    request::{QuestionKind, Request, Selector},
    result::*,
};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::internal::InternalError;
use archsig_common::{issue::Location, types::Type};
use archsig_input::{
    archmap::{Slot, Subject, Value},
    law::ast::{BinOp, ExprKind, UnOp},
};
use archsig_input::{input::CheckedInputs, result::Signal};
mod indexes;
mod results;
mod state;
pub(super) use indexes::InputIndexes;
use results::ResultStore;
use state::{EvaluationState, ScopedReplace};
mod answer_binding;
pub(super) mod architecture_environment;
pub(super) mod field_read;
mod law_evaluation;
mod object_reading_environment;
mod object_view_family;
pub(super) mod ordinary;
pub(in crate::observed) use answer_binding::AnswerBinding;
pub(in crate::observed) use ordinary::Plan as OrdinaryPlan;
mod answer_dependency;
mod answer_projection;
mod answer_projection_condition;
pub(super) mod change_affine;
pub(super) mod change_evaluation;
pub(super) mod change_search;
pub(super) mod completion;
mod conjunction;
mod context_candidates;
mod correspondence_path;
pub(super) mod dependent_family;
pub(super) mod family;
mod family_cache;
pub(super) mod field_change;
pub(super) mod finite_law_valuations;
mod internal_path;
mod law_index;
pub(super) mod local_read;
mod map_application;
mod numeric_guard;
pub(super) mod numeric_law_function;
pub(super) mod numeric_object_function;
pub(super) mod numeric_parameters;
mod numeric_slots;
pub(super) mod owned_binding;
pub(super) mod owned_call;
pub(super) mod owned_family;
pub(super) mod owned_type;
mod path_composition;
mod path_condition;
mod primitive_valuation;
pub(super) mod quotient_affine;
pub(super) mod quotient_evaluation;
pub(super) mod relation_instances;
pub(super) mod repair_problem;
mod term_comparison_validation;
pub(super) mod universal;
mod validation_identity;
mod verified_support;

use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
};

/// 入力照合中の metadata。Source の commit までは結果の理由へ昇格しない。
#[derive(Clone, Debug)]
pub(crate) struct PendingMissing {
    pub fact: Fact,
}
#[derive(Clone, Debug)]
pub(crate) struct SourceAnalysis {
    pub(super) condition_failed: bool,
    pub(super) condition_pending: bool,
    pub(super) symbolic: Option<Box<super::term::affine::Value>>,
    pub(super) comparison: Option<Box<AffinePredicate>>,
    pub scope: Scope,
    pub known_value: Option<Scalar>,
    pub affine: Option<Box<super::affine::Form>>,
    pub missing: Option<PendingMissing>,
    pub support: Support,
    pub scalar_scope: Option<Scope>,
}

#[derive(Clone, PartialEq, Eq)]
struct SourceValue {
    // 欠測と分けて、原式の構成条件が反証されたことを伝える。
    condition_failed: bool,
    // 通常の欠測値と分けて、原式の構成条件が未確定であることを伝える。
    condition_pending: bool,
    symbolic: Option<Box<super::term::affine::Value>>,
    comparison: Option<Box<AffinePredicate>>,
    scope: Scope,
    known_value: Option<Scalar>,
    affine: Option<Box<super::affine::Form>>,
    support: Support,
    scalar_scope: Option<Scope>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct AffinePredicate {
    expression: usize,
    op: BinOp,
    left: super::affine::Form,
    right: super::affine::Form,
    bound_axes: Vec<super::affine::Parameter>,
}

/// 元の左右は未確定のまま、差だけが定数になった比較の再分析結果。
struct AffineComparison {
    analysis: SourceAnalysis,
    value: Scalar,
    residual: Scalar,
    operands: [NodeRef; 2],
}

#[derive(Clone)]
enum LexicalOrigin {
    Let(usize),
    Iteration(usize),
    Universal(usize),
    Pattern {
        matching: usize,
        arm: usize,
        binder: data::Binder,
    },
}

type ScopedMatchBindings = (usize, BTreeMap<String, SourceValue>);

type SourceCacheEntry = (usize, (usize, usize), Vec<Binding>, SourceAnalysis);
type FrameInputs = (Vec<Binding>, BTreeMap<String, SourceValue>, Scope);
type NodeRefKey = (super::call::Context, usize);
// 同じ検査epochの成功値は不変。利用側が必要とする部分だけをコピーする。
type IterationInputs = std::rc::Rc<(NodeRef, Scalar, IterationAnalysis)>;

// 元collectionの値は照合中だけ必要。binderの利用側へは実memberと、
// その利用に必要なScope・支持だけを渡し、cutoff別memoに集合全体を残さない。
#[derive(Clone)]
struct IterationAnalysis {
    scope: Scope,
    support: Support,
}

// 検査済み型反復は同じGraphのepochでだけcutoffを跨ぐ。通常経路の成功と混ぜない。
// Graphのアドレスは同一性の比較専用で、参照解除しない。epochの失効でentryも破棄する。
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum IterationKey {
    Cutoff(usize, usize),
    Typed { graph: *const Graph, index: usize },
}
type CompletionValues = Vec<(Fact, NodeRef, Scalar)>;
type DottedPrefix = ((usize, usize), Type);
type DottedOccurrence = (usize, usize);

// 不変の検査済み入力だけから完全照合したtoken・型を共有する。
// Graphの値・束縛・Scope・producerの照合成功は含めない。
#[derive(Default)]
struct DottedInputCache {
    types: BTreeMap<usize, Vec<DottedPrefix>>,
    occurrences: BTreeMap<(usize, usize), Option<DottedOccurrence>>,
}

// 純粋AST計算の全入力。Graphの照合成功とは別に保持する。
#[derive(Clone, PartialEq, Eq)]
struct ScopedKey {
    // localの必要欠測収集と、通常評価の全出現記録を混同しない。
    value_read: bool,
    expression: usize,
    variables: BTreeMap<String, SourceValue>,
    base: Scope,
    reading: String,
    context: Option<super::call::Context>,
    scoped: Option<super::call::Context>,
    universal: Option<universal::AnalysisContext>,
    completions: CompletionValues,
}
// node/Contextの不変prefix identityと全隠しregistryを照合して成功を再利用する。
// 旧prefixの内容は複製せず、可変アクセス・clone後は内容が同値でも再検査する。
// nodeの追加は既出DAGの意味を変えない。新frameも旧prefixから必ず除外される
// producerを持つ場合だけ許す。新iteration/caseも同じprefix境界を守る。
// 既存metadataの改変は全て失効させる。
#[derive(Clone)]
struct ValidationSnapshot {
    node_identity: std::rc::Rc<()>,
    node_len: usize,
    context_identity: std::rc::Rc<()>,
    context_len: usize,
    frames: super::result::GraphPrefix,
    iterations: Vec<super::call::Iteration>,
    // 検査付き追加だけを経た表の旧prefixは、内容を複製せず同一性で照合する。
    iteration_identity: Option<std::rc::Rc<()>>,
    iteration_len: usize,
    instances: super::result::GraphPrefix,
    cases: super::result::GraphPrefix,
    witnesses: super::result::GraphPrefix,
    requests: super::result::GraphPrefix,
    answers: super::result::GraphPrefix,
}
impl ValidationSnapshot {
    fn tick(control: &Control) -> Result<(), ValidationFailure> {
        control.checkpoint(Checkpoint::FiniteIteration)?;
        Ok(())
    }
    fn copy<T: Clone>(items: &[T], control: &Control) -> Result<Vec<T>, ValidationFailure> {
        let mut copied = Vec::new();
        for item in items {
            Self::tick(control)?;
            copied.push(item.clone());
            Self::tick(control)?;
        }
        Ok(copied)
    }
    fn after(
        refs: impl Iterator<Item = NodeRef>,
        limit: usize,
        control: &Control,
    ) -> Result<bool, ValidationFailure> {
        for reference in refs {
            Self::tick(control)?;
            let after = reference.0 >= limit;
            Self::tick(control)?;
            if after {
                return Ok(true);
            }
        }
        Ok(false)
    }
    #[cfg(test)]
    fn matches(&self, g: &Graph, control: &Control) -> Result<bool, ValidationFailure> {
        self.matches_with_registry(g, control, true)
    }
    fn matches_with_registry(
        &self,
        g: &Graph,
        control: &Control,
        registry_read: bool,
    ) -> Result<bool, ValidationFailure> {
        Self::tick(control)?;
        if self.node_len > g.nodes.len()
            || self.context_len != self.node_len
            || g.contexts.len() != g.nodes.len()
            || g.frames.len() < self.frames.len
            || g.cases.len() < self.cases.len
            || g.instances.len() < self.instances.len
            || g.iterations.len() < self.iteration_len
        {
            return Ok(false);
        }
        if !std::rc::Rc::ptr_eq(&self.node_identity, &g.nodes.prefix_identity())
            || !std::rc::Rc::ptr_eq(&self.context_identity, &g.contexts.prefix_identity())
        {
            return Ok(false);
        }
        if !self.frames.retained_in(&g.frames)
            || !self.cases.retained_in(&g.cases)
            || !self.instances.retained_in(&g.instances)
            || !self.witnesses.same(&g.universal_witnesses)
            || !self.requests.same(&g.requests)
            || !self.answers.same(&g.checked_answers)
        {
            return Ok(false);
        }
        if self.iteration_len > 0 {
            if let Some(saved) = &self.iteration_identity {
                if !std::rc::Rc::ptr_eq(saved, &g.iterations.prefix_identity()) {
                    return Ok(false);
                }
            } else {
                for (a, b) in g.iterations.iter().zip(&self.iterations) {
                    if !validation_identity::iteration(a, b, control)? {
                        return Ok(false);
                    }
                }
            }
        }
        // 全registryの不在・一意性を読んだ成功だけが、旧producerを使う
        // 兄弟の追加に依存する。旧反復は上で identity または内容を照合済み。
        if registry_read {
            for frame in &g.frames[self.frames.len..] {
                if !Self::after(
                    std::iter::once(frame.source).chain(frame.arguments.iter().copied()),
                    self.node_len,
                    control,
                )? {
                    return Ok(false);
                }
            }
            // universal_graph_context と同じ
            // source/domainのcutoffで旧prefixから除外される追加だけを許す。
            // finiteだけが新しい反復は旧registryへ入るため、成功を失効させる。
            for iteration in &g.iterations[self.iteration_len..] {
                if !Self::after(
                    [iteration.source, iteration.domain].into_iter(),
                    self.node_len,
                    control,
                )? {
                    return Ok(false);
                }
            }
            // 既存instanceの全内容は上で照合済み。新しいmember/domainを参照する
            // 追加instanceは古いnodeのContextを変えないため、成功を破棄しない。
            for instance in &g.instances[self.instances.len..] {
                if !Self::after(
                    [instance.source, instance.domain, instance.member].into_iter(),
                    self.node_len,
                    control,
                )? {
                    return Ok(false);
                }
            }
        }
        for case in &g.cases[self.cases.len..] {
            if !Self::after(
                std::iter::once(case.seed)
                    .chain(std::iter::once(case.member).chain(match case.origin {
                        super::call::CompletionOrigin::Domain(domain) => Some(domain),
                        super::call::CompletionOrigin::Assignment => None,
                    }))
                    .chain(case.values.iter().copied()),
                self.node_len,
                control,
            )? {
                return Ok(false);
            }
        }
        Self::tick(control)?;
        Ok(true)
    }
    fn from_graph(g: &Graph, control: &Control) -> Result<Self, ValidationFailure> {
        let iteration_identity = g.iterations.checked_prefix_identity();
        Ok(Self {
            node_identity: g.nodes.prefix_identity(),
            node_len: g.nodes.len(),
            context_identity: g.contexts.prefix_identity(),
            context_len: g.contexts.len(),
            frames: g.frames.prefix(),
            iterations: if iteration_identity.is_none() {
                Self::copy(&g.iterations, control)?
            } else {
                vec![]
            },
            iteration_identity,
            iteration_len: g.iterations.len(),
            instances: g.instances.prefix(),
            cases: g.cases.prefix(),
            witnesses: g.universal_witnesses.prefix(),
            requests: g.requests.prefix(),
            answers: g.checked_answers.prefix(),
        })
    }
    // matches成功後の同じ不変Graph借用でだけ呼ぶ。検査済末尾追加の位置を記録する。
    fn extend_matching(&mut self, g: &Graph, control: &Control) -> Result<(), ValidationFailure> {
        Self::tick(control)?;
        self.node_identity = g.nodes.prefix_identity();
        self.context_identity = g.contexts.prefix_identity();
        self.node_len = g.nodes.len();
        self.context_len = g.contexts.len();
        self.frames = g.frames.prefix();
        self.instances = g.instances.prefix();
        self.cases = g.cases.prefix();
        let iteration_identity = g.iterations.checked_prefix_identity();
        if iteration_identity.is_some() {
            self.iterations.clear();
        } else {
            // 一般の可変アクセスを経たsuffixは、次回も内容を照合する。
            self.iterations
                .extend(Self::copy(&g.iterations[self.iteration_len..], control)?);
        }
        self.iteration_len = g.iterations.len();
        // witnesses/requests/answersはmatchesで長さと全内容が一致済み。
        Self::tick(control)?;
        self.iteration_identity = iteration_identity;
        Ok(())
    }
}

#[derive(Default)]
struct ValidationCache {
    epoch: std::rc::Rc<()>,
    // このcache内の成功が一度でも全Frame/Iteration registryを読んだ事実。
    // snapshot延長や内側guardでは戻さず、cacheの破棄と同時にだけ消す。
    registry_read: bool,
    checked: validation_checkpoint::SuccessSet,
    rechecked: validation_checkpoint::SuccessSet,
    sources: SourceCache,
    context_candidates: context_candidates::ContextIndex,
    frames: BTreeMap<(usize, usize), FrameInputs>,
    // 全域の成功にもprefix照合を要求し、Plan・局所軸・実call・補完を全てkeyにする。
    universal_frames: Vec<(usize, usize, universal::AnalysisContext, FrameInputs)>,
    universal_sources: Vec<(
        super::call::Context,
        usize,
        (usize, usize),
        Vec<Binding>,
        universal::AnalysisContext,
        SourceAnalysis,
    )>,
    iterations: BTreeMap<IterationKey, IterationInputs>,
    completion_seeds: BTreeMap<completion::MemoKey, completion::Seed>,
    completion_domains: BTreeMap<completion::DomainKey, Vec<NodeRef>>,
    completion_cases: BTreeMap<completion::MemoKey, CompletionValues>,
    completion_slots: BTreeMap<completion::SlotsKey, completion::SlotCollection>,
    family_aggregates: BTreeMap<NodeRef, std::rc::Rc<family_cache::Aggregate>>,
    family_domain_elements: BTreeMap<NodeRef, std::rc::Rc<std::collections::HashSet<NodeRef>>>,
    family_values: BTreeMap<(Option<NodeRef>, String), std::rc::Rc<family_cache::FamilyEnumerationCache>>,
    family_plans: Vec<(Request, Option<std::rc::Rc<family::Plan>>)>,
    family_instances: BTreeMap<usize, family_cache::CachedFamilyInstance>,
}
#[derive(Default)]
struct SourceCache {
    entries: Vec<SourceCacheEntry>,
    by_context: BTreeMap<super::call::Context, Vec<usize>>,
}
impl SourceCache {
    fn get(
        &self,
        context: super::call::Context,
        cutoff: usize,
        span: (usize, usize),
        bindings: &[Binding],
    ) -> Option<SourceAnalysis> {
        self.by_context
            .get(&context)?
            .iter()
            .map(|&index| &self.entries[index])
            .find(|(limit, at, actual, _)| *limit == cutoff && *at == span && actual == bindings)
            .map(|entry| entry.3.clone())
    }
    fn insert(&mut self, context: super::call::Context, entry: SourceCacheEntry) {
        // 同じ可変借用内で値と位置を追加する。途中に検査・再帰・checkpointを挟まない。
        let index = self.entries.len();
        self.entries.push(entry);
        self.by_context.entry(context).or_default().push(index);
        #[cfg(test)]
        data::observe_actual(
            self.entries[index].1,
            context,
            "source_cache_insert",
            self.entries[index].3.support.direct_facts().len(),
        );
    }
}

#[cfg(test)]
type NameTokenObserver = Box<dyn FnMut((usize, usize), super::call::Context)>;

// 同じ親Domainの検査中だけ借用する。再入先のvalidate_atには伝播しない。
#[derive(Clone, Copy)]
struct DomainEnumeration<'a> {
    arguments: &'a [NodeRef],
    enumeration: &'a super::finite::Enumeration,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum CapturedDomain {
    Finite(CapturedMembers),
    Type,
    Pending,
}
type CapturedMembers = std::sync::Arc<[Scalar]>;
type AssemblyDomain = (Quantifier, CapturedDomain);

fn domain_fingerprint(items: &[Scalar], control: &Control) -> Result<u64, ValidationFailure> {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let mut key = DefaultHasher::new();
    let mut pending = items.iter().rev().collect::<Vec<_>>();
    while let Some(value) = pending.pop() {
        control.checkpoint(Checkpoint::ConfigurationMap)?;
        std::mem::discriminant(value).hash(&mut key);
        match value {
            Scalar::Unit => {}
            Scalar::Bool(value) => value.hash(&mut key),
            Scalar::Text(value) => value.hash(&mut key),
            Scalar::Z(value) => value.hash(&mut key),
            Scalar::Q(numerator, denominator) => (numerator, denominator).hash(&mut key),
            Scalar::Fp { modulus, value } => (modulus, value).hash(&mut key),
            Scalar::Subject {
                snapshot,
                subject,
                entity,
            } => (snapshot, subject, entity).hash(&mut key),
            Scalar::Path(path) => {
                (&path.reading, &path.snapshot, &path.subject, &path.entity).hash(&mut key);
                if let Some(step) = &path.step {
                    step.word_tail.len().hash(&mut key);
                    pending.push(&step.target);
                    pending.extend(step.word_tail.iter().rev());
                    pending.push(&step.generator);
                }
            }
            Scalar::Term(term) => term.body.hash(&mut key),
            Scalar::Option { value, .. } => {
                value.is_some().hash(&mut key);
                pending.extend(value.as_deref());
            }
            Scalar::Tuple(items)
            | Scalar::List { items, .. }
            | Scalar::Set { items, .. }
            | Scalar::Data { args: items, .. } => {
                items.len().hash(&mut key);
                pending.extend(items.iter().rev());
            }
            Scalar::Map { pairs, .. } => {
                pairs.len().hash(&mut key);
                for (left, right) in pairs.iter().rev() {
                    pending.extend([right, left]);
                }
            }
        }
    }
    Ok(key.finish())
}

#[derive(Debug)]
pub(super) struct AssemblyCondition {
    pub(super) span: (usize, usize),
    pub(super) detail: &'static str,
    pub(super) values: (Scalar, Scalar),
    pub(super) support: Vec<Fact>,
}

#[derive(Default)]
pub(super) struct AssemblyTrace {
    fixed_design: bool,
    occurrences: BTreeMap<(Option<usize>, usize, Option<usize>), usize>,
    captured: BTreeMap<(Option<usize>, (usize, usize), Option<super::call::Context>), Vec<usize>>,
    pub(super) domains: Vec<AssemblyDomain>,
    pub(super) term_scope: Scope,
    finite_domains: BTreeMap<((usize, usize), usize, u64), Vec<CapturedMembers>>,
    pub(super) condition: Option<AssemblyCondition>,
    pub(super) scope: Scope,
    pub(super) support: BTreeSet<Fact>,
    pub(super) missing: BTreeSet<Fact>,
}

struct AssemblyProbe {
    value: SourceValue,
    trace: AssemblyTrace,
    missing: BTreeSet<Fact>,
    primitive: BTreeSet<Fact>,
}

pub(crate) struct Environment<'a> {
    pub(super) indexes: InputIndexes<'a>,
    pub(super) results: ResultStore,
    pub(super) state: EvaluationState,
    pub(super) control: Control,
    verified_supports: RefCell<verified_support::VerifiedSupportCache>,
}

impl<'a> Environment<'a> {
    pub(super) fn input_name(
        &self,
        name: &str,
    ) -> Result<archsig_common::names::QualifiedName, ValidationFailure> {
        self.indexes
            .inputs
            .law()
            .resolved_names()
            .get(name)
            .cloned()
            .ok_or_else(|| internal!("原始fieldの検査済み名がない").into())
    }

    pub(super) fn local_point(
        &self,
        declaration: &archsig_input::law::model::Declaration,
        bindings: &[(String, Scalar)],
    ) -> Result<
        (
            finite_law_valuations::FiniteLawRow,
            Vec<Fact>,
            Vec<quotient_evaluation::EvaluationNode>,
        ),
        ValidationFailure,
    > {
        self.local_point_mode(declaration, bindings, true, false)
    }
    pub(super) fn local_point_without_trace(
        &self,
        declaration: &archsig_input::law::model::Declaration,
        bindings: &[(String, Scalar)],
    ) -> Result<(finite_law_valuations::FiniteLawRow, Vec<Fact>), ValidationFailure> {
        let (row, missing, _) = self.local_point_mode(declaration, bindings, false, false)?;
        Ok((row, missing))
    }
    pub(super) fn conditional_local_point(
        &self,
        declaration: &archsig_input::law::model::Declaration,
        bindings: &[(String, Scalar)],
    ) -> Result<(finite_law_valuations::FiniteLawRow, Vec<Fact>), ValidationFailure> {
        let (row, missing, _) = self.local_point_mode(declaration, bindings, false, true)?;
        Ok((row, missing))
    }
    fn local_point_mode(
        &self,
        declaration: &archsig_input::law::model::Declaration,
        bindings: &[(String, Scalar)],
        capture_trace: bool,
        conditional: bool,
    ) -> Result<
        (
            finite_law_valuations::FiniteLawRow,
            Vec<Fact>,
            Vec<quotient_evaluation::EvaluationNode>,
        ),
        ValidationFailure,
    > {
        let archsig_input::law::model::Signature::Law { body, guard, .. } = declaration.signature
        else {
            return Err(internal!("局所評価の元Lawがない").into());
        };
        let outer = self.state.missing_slot_reads.scoped(Some(BTreeSet::new()));
        let prior = self.state.evaluation_capture.scoped(capture_trace.then(|| {
            quotient_evaluation::EvaluationCapture {
                selected: std::iter::once(body).chain(guard).collect(),
                nodes: vec![],
                roots: vec![],
                stack: vec![],
            }
        }));
        let result = if conditional {
            finite_law_valuations::evaluate_change_point(self, declaration, bindings, 0)
        } else {
            finite_law_valuations::evaluate_local_point(self, declaration, bindings)
        };
        let nodes = match (capture_trace, prior.restore()) {
            (true, Some(capture)) => capture.nodes,
            (false, None) => vec![],
            _ => return Err(internal!("局所読取りの記録状態が違う").into()),
        };
        let reads = outer
            .restore()
            .ok_or(internal!("局所Lawの欠測収集がない"))?;
        if let Some(outer) = self.state.missing_slot_reads.borrow_mut().as_mut() {
            outer.extend(reads.iter().cloned());
        }
        Ok((
            result?,
            reads
                .into_iter()
                .filter(|f| {
                    !self
                        .indexes
                        .primitive_valuation
                        .as_ref()
                        .is_some_and(|v| v.contains_key(f))
                })
                .collect(),
            nodes,
        ))
    }
    pub(super) fn with_assembly_domains<T>(
        &self,
        enabled: bool,
        fixed_design: bool,
        read: impl FnOnce() -> Result<T, ValidationFailure>,
    ) -> Result<(Result<T, ValidationFailure>, AssemblyTrace), ValidationFailure> {
        if !enabled {
            return Ok((read(), AssemblyTrace::default()));
        }
        let capture = self.state.assembly_domains.scoped(Some(AssemblyTrace {
            fixed_design,
            ..AssemblyTrace::default()
        }));
        let value = read();
        let trace = capture
            .restore()
            .ok_or(internal!("組立てViewの実量化収集がない"))?;
        Ok((value, trace))
    }

    fn fixed_assembly_read(&self) -> bool {
        self.state
            .assembly_domains
            .borrow()
            .as_ref()
            .is_some_and(|trace| trace.fixed_design)
    }

    fn probe_fixed_assembly(
        &self,
        read: impl FnOnce() -> Result<SourceValue, ValidationFailure>,
    ) -> Result<Option<AssemblyProbe>, ValidationFailure> {
        // Commit these observations only if the right operand settles the Boolean.
        let _occurrence = self.state.assembly_occurrence.scoped(None);
        let missing = self.state.missing_slot_reads.scoped(Some(BTreeSet::new()));
        let primitive = self.state.primitive_reads.scoped(Some(BTreeSet::new()));
        let _positions = self.state.unresolved_read_positions.scoped(Some(false));
        let (result, trace) = self.with_assembly_domains(true, true, read)?;
        match result {
            Ok(value) if !value.condition_failed && !value.condition_pending => {
                Ok(Some(AssemblyProbe {
                    value,
                    trace,
                    missing: missing.restore().ok_or(internal!("試読の欠測がない"))?,
                    primitive: primitive.restore().ok_or(internal!("試読の観測がない"))?,
                }))
            }
            Ok(_) | Err(ValidationFailure::UnsupportedExpression { .. }) => Ok(None),
            Err(error) => Err(error),
        }
    }

    fn retain_assembly_probe(
        &self,
        expression: usize,
        probe: AssemblyProbe,
    ) -> Result<SourceValue, ValidationFailure> {
        if let Some(trace) = self.state.assembly_domains.borrow_mut().as_mut() {
            trace.scope.merge(&probe.trace.scope);
            trace.term_scope.merge_quantifiers(&probe.trace.term_scope);
            trace.support.extend(probe.trace.support);
        }
        if let Some(missing) = self.state.missing_slot_reads.borrow_mut().as_mut() {
            missing.extend(probe.missing);
        }
        if let Some(primitive) = self.state.primitive_reads.borrow_mut().as_mut() {
            primitive.extend(probe.primitive);
        }
        for (index, (descriptor, domain)) in probe.trace.domains.into_iter().enumerate() {
            self.in_assembly_occurrence(expression, Some(index), || match domain {
                CapturedDomain::Finite(members) => {
                    self.capture_assembly_domain(&descriptor, None, Some(&members), false)
                }
                CapturedDomain::Type => self.capture_assembly_domain(&descriptor, None, None, true),
                CapturedDomain::Pending => {
                    self.capture_assembly_domain(&descriptor, None, None, false)
                }
            })?;
        }
        Ok(probe.value)
    }

    fn note_assembly_quantifier(&self, id: usize) -> Result<(), ValidationFailure> {
        use archsig_input::law::ast::{QuantDomain, QuantSplit};
        let mut capture = self.state.assembly_domains.borrow_mut();
        let Some(trace) = capture.as_mut().filter(|trace| trace.fixed_design) else {
            return Ok(());
        };
        let law = self.indexes.inputs.law();
        let expression = &law.exprs()[id];
        if let ExprKind::Quant { kind, var, split } = &expression.kind
            && let Some(ty) = &law.quantifier_types()[id]
        {
            let symbolic = matches!(
                split,
                QuantSplit::Fixed {
                    domain: QuantDomain::Type(_),
                    ..
                }
            ) && self.universal_symbolic_type(ty)?;
            trace.scope.add_quantifier(Quantifier {
                kind: *kind,
                name: var.name.clone(),
                ty: ty.clone(),
                domain: None,
                occurrence: if symbolic { var.span } else { expression.span },
                assembly_instance: None,
                context: self.state.scoped_context.get(),
            });
        }
        Ok(())
    }

    fn capture_assembly_condition(
        &self,
        span: (usize, usize),
        detail: &'static str,
        values: &(Scalar, Scalar),
        support: &[Fact],
    ) {
        let mut capture = self.state.assembly_domains.borrow_mut();
        if let Some(trace) = capture.as_mut().filter(|trace| trace.fixed_design)
            && trace.condition.is_none()
        {
            trace.condition = Some(AssemblyCondition {
                span,
                detail,
                values: values.clone(),
                support: support.to_vec(),
            });
        }
    }

    fn capture_assembly_domain(
        &self,
        descriptor: &Quantifier,
        value: Option<&SourceValue>,
        members: Option<&[Scalar]>,
        symbolic: bool,
    ) -> Result<(), ValidationFailure> {
        let mut capture = self.state.assembly_domains.borrow_mut();
        let Some(trace) = capture.as_mut() else {
            return Ok(());
        };
        if trace.fixed_design
            && let Some(value) = value
        {
            trace.scope.merge_metadata(&value.scope);
            trace
                .support
                .extend(value.support.to_flat_facts(&self.control)?.iter().cloned());
        }
        let key = (
            self.state.assembly_occurrence.get(),
            descriptor.occurrence,
            descriptor.context,
        );
        let prior = trace.captured.entry(key).or_default();
        for &index in prior.iter() {
            self.tick()?;
            let same = match (&trace.domains[index].1, members, symbolic) {
                (CapturedDomain::Finite(old), Some(new), _) => old.as_ref() == new,
                (CapturedDomain::Type, None, true) | (CapturedDomain::Pending, None, false) => true,
                _ => false,
            };
            if same {
                return Ok(());
            }
        }
        prior.push(trace.domains.len());
        let domain = match members {
            Some(items) => {
                let fingerprint = domain_fingerprint(items, &self.control)?;
                let domains = trace
                    .finite_domains
                    .entry((descriptor.occurrence, items.len(), fingerprint))
                    .or_default();
                let mut shared = None;
                for domain in domains.iter() {
                    self.tick()?;
                    if domain.as_ref() == items {
                        shared = Some(domain.clone());
                        break;
                    }
                }
                let domain = shared.unwrap_or_else(|| {
                    let domain = CapturedMembers::from(items);
                    domains.push(domain.clone());
                    domain
                });
                CapturedDomain::Finite(domain)
            }
            None if symbolic => CapturedDomain::Type,
            None => CapturedDomain::Pending,
        };
        trace.domains.push((descriptor.clone(), domain));
        Ok(())
    }

    fn in_assembly_occurrence<T>(
        &self,
        expression: usize,
        member: Option<usize>,
        read: impl FnOnce() -> Result<T, ValidationFailure>,
    ) -> Result<T, ValidationFailure> {
        let context = {
            let mut capture = self.state.assembly_domains.borrow_mut();
            capture.as_mut().map(|trace| {
                let next = trace.occurrences.len();
                *trace
                    .occurrences
                    .entry((self.state.assembly_occurrence.get(), expression, member))
                    .or_insert(next)
            })
        };
        let _occurrence =
            context.map(|context| self.state.assembly_occurrence.scoped(Some(context)));
        read()
    }

    pub(in crate::observed) fn fixed_values(&self) -> Vec<(Fact, Scalar)> {
        let mut values = self
            .state
            .architecture_values()
            .into_iter()
            .collect::<BTreeMap<_, _>>();
        if let Some(primitive) = &self.indexes.primitive_valuation {
            values.extend(primitive.iter().map(|(f, v)| (f.clone(), v.clone())));
        }
        values.into_iter().collect()
    }
    pub(super) fn select_local_object(
        &mut self,
        w: &super::construction_result::ArchitectureWitness,
        c: &Control,
    ) -> Result<(), ValidationFailure> {
        self.indexes.valuation_domain = indexes::ValuationDomain::Object;
        self.indexes.object = Some(std::sync::Arc::new(
            super::object_evaluate::ObjectDomain::from_readings(
                self.indexes.inputs,
                w.readings(),
                0,
                c,
            )?,
        ));
        Ok(())
    }

    pub(in crate::observed) fn object_field_value(
        &self,
        position: &Fact,
    ) -> Result<Option<(Scalar, Fact)>, ValidationFailure> {
        let Some(domain) = self.object_domain() else {
            return Ok(None);
        };
        if domain.identity.constructed_context().is_none() {
            return Ok(None);
        }
        let field = self.indexes.field(
            &self.state,
            &position.snapshot,
            &position.subject,
            position
                .field
                .as_deref()
                .ok_or(internal!("構成対象のfieldがない"))?,
        )?;
        self.object_field_value_descriptor(position, field)
    }

    fn object_field_value_descriptor(
        &self,
        position: &Fact,
        field: &'a archsig_input::archmap::Field,
    ) -> Result<Option<(Scalar, Fact)>, ValidationFailure> {
        let Some(domain) = self.object_domain() else {
            return Ok(None);
        };
        if domain.identity.constructed_context().is_none() {
            return Ok(None);
        }
        let Slot::Known { atom, .. } = &field.slot else {
            return Ok(None);
        };
        if !crate::construction::has_reference(self.indexes.inputs, &field.ty, &self.control)
            .map_err(|e| match e {
                crate::construction::ConstructionFailure::Stopped(s) => ValidationFailure::Stop(s),
                e => e
                    .internal_context(format!("対象fieldの参照型: {e:?}"))
                    .into(),
            })?
        {
            return Ok(None);
        }
        let Some(raw) = self.indexes.raw_observed_scalar(field, &self.control)? else {
            return Ok(None);
        };
        let Some(moved) = self.project_object_field_descriptor(position, field, &raw)? else {
            return Ok(None);
        };
        let mut fact = position.clone();
        fact.atom = Some(atom.clone());
        Ok(Some((moved, fact)))
    }

    /// 元入力の候補値を、保存したpinを変えず選択対象の参照域へ読む。
    fn project_object_field(
        &self,
        position: &Fact,
        raw: &Scalar,
    ) -> Result<Option<Scalar>, ValidationFailure> {
        let Some(domain) = self.object_domain() else {
            return Ok(None);
        };
        let Some(construction) = domain.identity.constructed_context() else {
            return Ok(None);
        };
        let Some(_) = construction.transport() else {
            return Ok(None);
        };
        if !construction
            .local_domain()
            .known()
            .iter()
            .any(|f| f.snapshot == position.snapshot && f.subject == position.subject)
        {
            return Ok(None);
        }
        let field = self.indexes.field(
            &self.state,
            &position.snapshot,
            &position.subject,
            position
                .field
                .as_deref()
                .ok_or(internal!("構成対象のfieldがない"))?,
        )?;
        self.project_object_field_descriptor(position, field, raw)
    }

    fn project_object_field_descriptor(
        &self,
        position: &Fact,
        field: &'a archsig_input::archmap::Field,
        raw: &Scalar,
    ) -> Result<Option<Scalar>, ValidationFailure> {
        let Some(domain) = self.object_domain() else {
            return Ok(None);
        };
        let Some(construction) = domain.identity.constructed_context() else {
            return Ok(None);
        };
        let Some(transport) = construction.transport() else {
            return Ok(None);
        };
        if !construction
            .local_domain()
            .known()
            .iter()
            .any(|f| f.snapshot == position.snapshot && f.subject == position.subject)
        {
            return Ok(None);
        }
        if !crate::construction::has_reference(self.indexes.inputs, &field.ty, &self.control)
            .map_err(|e| match e {
                crate::construction::ConstructionFailure::Stopped(s) => ValidationFailure::Stop(s),
                e => e
                    .internal_context(format!("対象fieldの参照型: {e:?}"))
                    .into(),
            })?
        {
            return Ok(None);
        }
        let moved = super::value_transport::transport_references(
            raw,
            self.indexes.inputs,
            transport,
            &self.control,
        )
        .map_err(|e| match e {
            crate::construction::ConstructionFailure::Stopped(s) => ValidationFailure::Stop(s),
            e => e.internal_context(format!("対象のfield輸送: {e:?}")).into(),
        })?;
        Ok((!data::equal(raw, &moved, &self.control)?).then_some(moved))
    }
    pub(in crate::observed) fn with_prepared(
        prepared: &'a super::PreparedObserved,
        control: &Control,
    ) -> Result<Self, Signal> {
        let mut environment =
            Self::with_requests(prepared.inputs(), prepared.requests().requests(), control)?;
        environment.indexes.object = prepared
            .object
            .as_ref()
            .map(|o| std::sync::Arc::new(o.domain.clone()));
        environment.indexes.object_instance =
            prepared.object.as_ref().map(|object| &object.instance);
        environment.indexes.object_values = prepared
            .object
            .as_ref()
            .and_then(|object| object.values.as_deref());
        Ok(environment)
    }
    pub(in crate::observed) fn with_requests(
        inputs: &'a CheckedInputs,
        requests: &'a [Request],
        control: &Control,
    ) -> Result<Self, Signal> {
        let mut environment = Self::new(inputs, control)?;
        environment.indexes.original_requests = Some(requests);
        Ok(environment)
    }

    pub fn new(inputs: &'a CheckedInputs, control: &Control) -> Result<Self, Signal> {
        Ok(Self {
            indexes: InputIndexes::new(inputs, control)?,
            results: ResultStore::default(),
            state: EvaluationState::default(),
            control: control.clone(),
            verified_supports: RefCell::new(verified_support::VerifiedSupportCache::default()),
        })
    }

    pub(super) fn finite_values(
        &self,
        ty: &Type,
        observer: &mut dyn FnMut(&'static str, usize),
    ) -> Result<super::finite::Enumeration, ValidationFailure> {
        // callbackは元の不変三表だけを読む。依存を再構成する呼出しごとに走査し、
        // Source解析・生成済みDomainの再検査へ実評価の結果を転記しない。
        let observer = RefCell::new(observer);
        super::finite::values(
            ty,
            self.indexes.inputs.law(),
            &self.control,
            &mut |entity| {
                self.indexes
                    .reference_roster(&self.control, entity, &mut |index| {
                        observer.borrow_mut()("ref_roster", index)
                    })
            },
            &mut |index| observer.borrow_mut()("type_enum", index),
        )
    }
    pub(super) fn dynamic_finite_values(
        &self,
        ty: &Type,
        observer: &mut dyn FnMut(&'static str, usize),
    ) -> Result<Option<super::finite::Enumeration>, ValidationFailure> {
        let observer = RefCell::new(observer);
        super::finite::values_if_finite_with_owned(
            &ty.erase(),
            self.indexes.inputs.law(),
            &self.control,
            &mut |entity| {
                self.indexes
                    .reference_roster(&self.control, entity, &mut |index| {
                        observer.borrow_mut()("ref_roster", index)
                    })
            },
            &mut |_, _| Err(internal!("消去型の有限域にOwnedが残った").into()),
            &mut |index| observer.borrow_mut()("type_enum", index),
        )
        .map(|domain| domain.map(|domain| domain.enumeration))
    }

    pub(super) fn tick(&self) -> Result<(), ValidationFailure> {
        self.control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(ValidationFailure::Stop)
    }

    pub fn fact(&self, f: &Fact) -> Result<(), InternalError> {
        let s = self.indexes.subject(&f.snapshot, &f.subject)?;
        match (&f.field, &f.atom) {
            (None, None) => Ok(()),
            (Some(field), atom) => {
                let field = self.indexes.field(&self.state, &s.snapshot, &s.id, field)?;
                match (&field.slot, atom) {
                    (Slot::Missing, None) => Ok(()),
                    (Slot::Known { atom: a, .. }, Some(b)) if a == b => Ok(()),
                    _ => Err(internal!("FactPointer が原始 slot と合わない")),
                }
            }
            _ => Err(internal!("subject 存在に atom が付いている")),
        }
    }
    pub fn validate(&self, graph: &Graph, node: &Node) -> Result<(), ValidationFailure> {
        self.validate_at(graph, node, graph.nodes.len())
    }
    pub(super) fn recheck_node(
        &self,
        graph: &Graph,
        node: &Node,
        index: usize,
    ) -> Result<(), ValidationFailure> {
        self.validate_at(graph, node, index)
    }
    #[cfg(test)]
    pub(super) fn observe_optional_name_token(
        &self,
        observer: impl FnMut((usize, usize), super::call::Context) + 'static,
    ) {
        *self.state.name_token_observer.borrow_mut() = Some(Box::new(observer));
    }
    // 新規挿入時は prefix の長さ、既存 node はその挿入位置を cutoff とする。
    // 後からできた Source/Evaluation を、先行 Scalar の証人にしない。
    pub(super) fn validate_at(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(), ValidationFailure> {
        self.validate_at_with_domain(graph, node, limit, None)
    }
    fn validate_at_with_domain(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
        domain: Option<DomainEnumeration<'_>>,
    ) -> Result<(), ValidationFailure> {
        if self.indexes.primitive_valuation.is_some() {
            return Err(internal!("候補代入の環境を観測Graphの検査へ使えない").into());
        }
        self.validation_graph_session(graph, || {
            self.tick()?;
            let context = graph.context_at(limit);
            // 渡されたcloneや未挿入nodeには既存nodeの照合成功を使わない。
            let resident = graph
                .nodes
                .get(limit)
                .is_some_and(|actual| std::ptr::eq(actual, node));
            let key = (context, limit);
            if resident
                && !self.field_read_collecting()
                && self.results.cache.borrow().checked.contains(&key)
            {
                return Ok(());
            }
            let previous = self.state.context.scoped(Some(context));
            let old_cutoff = self.state.cutoff.scoped(limit);
            // 原producerの再検査は、そのnode自身のPlanから始める。呼出し側の
            // 記号分析・数値補完を、別case/旧callerの通常Sourceへ持ち込まない。
            let previous_universal = self.state.universal_context.scoped(None);
            let previous_completion = self.state.completion_values.scoped(Vec::new());
            let result = (|| {
                let _architecture = self.enter_architecture(graph)?;
                if let Some(Payload::Construction(value)) = &node.payload {
                    if context.frame.is_some()
                        || context.iteration.is_some()
                        || context.instance.is_some()
                        || context.case.is_some()
                    {
                        return Err(internal!("native構成が元Requestのroot contextでない").into());
                    }
                    let request = graph
                        .requests
                        .get(context.request)
                        .ok_or(internal!("native構成の元Requestがない"))?;
                    if self
                        .indexes
                        .original_requests
                        .is_none_or(|original| original.get(context.request) != Some(request))
                    {
                        return Err(internal!("native構成のRequestが元入力と違う").into());
                    }
                    super::public_map::validate_origin(self, graph, request, value)?;
                    super::public_compare::validate_position(value, limit)?;
                    super::result_kind::recheck(self, graph, value, limit)?;
                    for r in node
                        .arguments
                        .iter()
                        .chain(&node.evidence)
                        .chain(node.conditions().iter())
                        .chain(
                            node.scope
                                .quantifiers
                                .iter()
                                .filter_map(|q| q.domain.as_ref()),
                        )
                        .chain(
                            node.reasons
                                .iter()
                                .flat_map(|reason| reason.dependencies.iter()),
                        )
                    {
                        if r.0 >= limit {
                            return Err(internal!("native構成が未出のnodeを参照した").into());
                        }
                        self.validate_at(graph, graph.get(*r)?, r.0)?;
                    }
                    return super::construction_result::validate_shape(graph, node);
                }
                if node.ty == NodeType::ObservationPlan {
                    super::needed::validate_node(graph, node, limit, &self.control)?;
                    let request = graph
                        .requests
                        .get(context.request)
                        .ok_or(internal!("planの元要求がない"))?;
                    if self
                        .indexes
                        .original_requests
                        .is_some_and(|original| original.get(context.request) != Some(request))
                    {
                        return Err(internal!("planの要求が元の解決済み要求と違う").into());
                    }
                    for (index, answer) in super::needed::sources(graph, request, &self.control)? {
                        if self.indexes.original_requests.is_some_and(|original| {
                            original.get(index) != graph.requests.get(index)
                        }) {
                            return Err(internal!("planの依存要求が元の解決済み要求と違う").into());
                        }
                        self.validate_answer(graph, &graph.requests[index], answer)?;
                    }
                    return Ok(());
                }
                if self.validate_view_family_evaluation(graph, node, limit)? {
                    return Ok(());
                }
                if self.validate_object_reading_result(graph, node, limit)? {
                    return Ok(());
                }
                self.validate_evaluation_environment(graph, node, limit)?;
                if let Some(case) = context.case {
                    *self.state.completion_values.borrow_mut() =
                        self.completion_values(graph, case)?;
                }
                if self.validate_field_read(graph, node, limit)? {
                    return Ok(());
                }
                if self.validate_in_domain(graph, node, limit)? {
                    return Ok(());
                }
                if self.validate_ordinary(graph, node, limit)? {
                    return Ok(());
                }
                if let Some(active) = self.universal_node_context(graph, node, limit)? {
                    self.with_universal(active, || {
                        self.validate_in_context(graph, node, limit, domain)
                    })
                } else {
                    self.validate_in_context(graph, node, limit, domain)
                }
            })()
            .map_err(|failure| match failure {
                ValidationFailure::UnsupportedExpression { feature, .. } => {
                    ValidationFailure::Internal(internal!(format!(
                        "未対応の元式から生成済みnodeを照合できない: {feature}"
                    )))
                }
                other => other,
            });
            previous_completion.restore();
            previous_universal.restore();
            old_cutoff.restore();
            previous.restore();
            if resident && result.is_ok() {
                self.results.cache.borrow_mut().checked.insert(key);
            }
            result
        })
    }
    pub(super) fn validation_graph_session<T>(
        &self,
        graph: &Graph,
        run: impl FnOnce() -> Result<T, ValidationFailure>,
    ) -> Result<T, ValidationFailure> {
        if self.state.validation_depth.get() != 0 {
            return self.state.validation_session(&self.results, run);
        }
        stacker::maybe_grow(256 * 1024, 1024 * 1024, || {
            self.tick()?;
            graph.tick()?;
            let registry_read = self.results.cache.borrow().registry_read;
            let same = self
                .results
                .validation_snapshot
                .borrow()
                .as_ref()
                .map(|s| s.matches_with_registry(graph, &self.control, registry_read))
                .transpose();
            let same = match same {
                Ok(value) => value.unwrap_or(false),
                Err(failure) => {
                    self.results.clear_validation();
                    self.results.validation_snapshot.replace(None);
                    return Err(failure);
                }
            };
            if !same {
                self.results.clear_validation();
            }
            let _graph_guard = self.state.validation_graph.scoped(Some(graph));
            let depth_guard = self.state.validation_depth.scoped(1);
            let result = self.state.validation_session(&self.results, run);
            depth_guard.restore();
            // 停止後に返された完成済みの部分結果は保持し、cacheの追加計算は行わない。
            if result.is_ok() && self.control.stop_reason().is_none() {
                let saved = (|| {
                    let mut snapshot = self.results.validation_snapshot.borrow_mut();
                    if same {
                        if let Some(previous) = snapshot.as_mut() {
                            return previous.extend_matching(graph, &self.control);
                        }
                    }
                    *snapshot = Some(ValidationSnapshot::from_graph(graph, &self.control)?);
                    Ok(())
                })();
                if let Err(failure) = saved {
                    self.results.clear_validation();
                    self.results.validation_snapshot.replace(None);
                    return Err(failure);
                }
            } else {
                self.results.clear_validation();
                self.results.validation_snapshot.replace(None);
            }
            result
        })
    }

    /// 検証成功後、同じGraphへ自身のAnswerを一件だけ追加した公開境界。
    /// 他の成功は失効させ、自己依存しない元RequestのSourceだけを引き継ぐ。
    pub(super) fn keep_published_local_source(
        &self,
        graph: &Graph,
        index: usize,
        request: &Request,
        answer: &Answer,
    ) {
        let Some(source) = super::local_result::published_source(graph, request, answer) else {
            return;
        };
        let registry_read = self.results.cache.borrow().registry_read;
        self.results.clear_validation();
        let mut saved = self.results.validation_snapshot.borrow_mut();
        let Some(snapshot) = saved.as_mut() else {
            return;
        };
        if self.control.stop_reason().is_some()
            || self.state.validation_depth.get() != 0
            || snapshot.node_len != graph.nodes.len()
            || snapshot.context_len != graph.contexts.len()
            || !std::rc::Rc::ptr_eq(&snapshot.node_identity, &graph.nodes.prefix_identity())
            || !std::rc::Rc::ptr_eq(
                &snapshot.context_identity,
                &graph.contexts.prefix_identity(),
            )
            || graph.checked_answers.len() != snapshot.answers.len + 1
            || !snapshot.answers.retained_in(&graph.checked_answers)
            || graph.checked_answers[..snapshot.answers.len]
                .iter()
                .any(|(prior, _)| *prior == index)
            || graph.requests.get(index) != Some(request)
            || graph
                .checked_answers
                .last()
                .is_none_or(|(actual, a)| *actual != index || a != answer)
        {
            *saved = None;
            return;
        }
        // Sourceが読んだregistryの不在・一意性も、従来どおり後続追加で失効させる。
        self.results.cache.borrow_mut().registry_read = registry_read;
        snapshot.answers = graph.checked_answers.prefix();
        self.results.remember(source);
    }

    fn resolve_analysis(
        &self,
        graph: &Graph,
        mut analysis: SourceAnalysis,
        arguments: &[NodeRef],
    ) -> Result<SourceAnalysis, ValidationFailure> {
        for reference in arguments {
            self.tick()?;
            let node = graph.get(*reference)?;
            if matches!(&node.payload, Some(Payload::Evaluation { .. })) {
                self.recheck_evaluation(graph, *reference)?;
            } else {
                self.validate_at(graph, node, reference.0)?;
            }
            analysis.scope.merge_quantifiers(&node.scope);
            if let Some(scope) = &mut analysis.scalar_scope {
                scope.merge_quantifiers(&node.scope);
            }
        }
        Ok(analysis)
    }
    /// finish の理由集合を元 Source と実子から再構成し、欠測理由の省略も拒否する。
    /// 通常値が導出できても、元fieldの欠測・実引数の理由は保持する。
    fn evaluation_missing_reasons(
        &self,
        graph: &Graph,
        node: &Node,
        expression: NodeRef,
        children: &[NodeRef],
        missing: Option<&PendingMissing>,
    ) -> Result<(), ValidationFailure> {
        self.tick()?;
        let mut reasons = Vec::new();
        reasons.extend(self.evaluation_child_reasons(graph, expression, children)?);
        if let Some(missing) = missing {
            let request = graph
                .requests
                .get(self.current_context(graph).request)
                .ok_or(internal!("欠測Evaluationの元Requestがない"))?;
            reasons.push(Reason {
                kind: ReasonKind::Missing,
                request: request.id.clone(),
                dependencies: vec![expression],
                missing: vec![missing.fact.clone()],
                location: Some(Location::Law {
                    span: self.expression_span(graph, expression)?,
                }),
            });
        }
        if let Some(reason) = self.map_condition_reason(
            graph,
            expression,
            children,
            self.state.cutoff.get().min(graph.nodes.len()),
        )? {
            reasons.push(reason);
        }
        if let Some(reason) = self.path_condition_reason(
            graph,
            expression,
            children,
            self.state.cutoff.get().min(graph.nodes.len()),
        )? {
            reasons.push(reason)
        }
        if let Some(reason) = self.term_algorithm_reason(graph, expression, children)? {
            reasons.push(reason);
        }
        if let Some(reason) = self.universal_opaque_reason(
            graph,
            expression,
            children,
            match &node.payload {
                Some(Payload::Evaluation { value, .. }) => *value,
                _ => return Err(internal!("算法理由の対象がEvaluationでない").into()),
            },
        )? {
            reasons.push(reason);
        }
        if let Some(reason) = self.owned_call_condition_reason(
            graph,
            expression,
            children,
            self.state.cutoff.get().min(graph.nodes.len()),
        )? {
            reasons.push(reason);
        }
        if let Some((checks, _support)) = self.owned_call_inputs(
            graph,
            expression,
            children,
            self.state.cutoff.get().min(graph.nodes.len()),
        )? {
            let request = graph
                .requests
                .get(self.current_context(graph).request)
                .ok_or(internal!("所属欠測の元Requestがない"))?;
            let span = self.expression_span(graph, expression)?;
            for fact in checks.missing {
                reasons.push(Reason {
                    kind: ReasonKind::Missing,
                    request: request.id.clone(),
                    dependencies: vec![expression],
                    missing: vec![fact],
                    location: Some(Location::Law { span }),
                });
            }
        }
        sort_reasons(&mut reasons);
        if node.reasons.len() != reasons.len() {
            return Err(internal!("Evaluationの元欠測理由数が違う").into());
        }
        for (actual, expected) in node.reasons.iter().zip(&reasons) {
            self.tick()?;
            if actual.wire() != expected.wire() {
                return Err(internal!("Evaluationの元欠測理由・依存Source・位置が違う").into());
            }
            self.tick()?;
        }
        self.tick()?;
        Ok(())
    }
    pub(super) fn term_algorithm_reason(
        &self,
        graph: &Graph,
        source: NodeRef,
        children: &[NodeRef],
    ) -> Result<Option<Reason>, ValidationFailure> {
        self.tick()?;
        // 全称templateの各出現は、wholeの元Domain付き算法理由を既存の全称経路が再構成する。
        if self.universal_source_root(graph, source)?.is_some() {
            return Ok(None);
        }
        let span = self.expression_span(graph, source)?;
        let Some(&id) = self.indexes.inputs.law().program().expressions.get(&span) else {
            return Ok(None);
        };
        let law = self.indexes.inputs.law();
        let mut types = Vec::new();
        let method = match &law.exprs()[id].kind {
            ExprKind::Binary {
                op: BinOp::Eq | BinOp::Ne | BinOp::In,
                lhs,
                rhs,
            } if super::term::contains(
                law.expr_type(*lhs).ok_or(internal!("Term比較元型がない"))?,
                law,
                &self.control,
            )? =>
            {
                if children.len() != 2 {
                    return Err(internal!("Term比較の元実引数数が違う").into());
                }
                let a = self.evaluation(graph, children[0])?.2;
                let b = self.evaluation(graph, children[1])?.2;
                if a.is_none() || b.is_none() {
                    return Ok(None);
                }
                types.extend([
                    law.expr_type(*lhs)
                        .ok_or(internal!("Term左型がない"))?
                        .clone(),
                    law.expr_type(*rhs)
                        .ok_or(internal!("Term右型がない"))?
                        .clone(),
                ]);
                "finite enumeration or Z/Q affine normalization for extensional Term equality"
            }
            ExprKind::Call { callee, args }
                if matches!(law.expr_type(*callee), Some(Type::Term(..))) =>
            {
                if children.len() != args.len() + 1 {
                    return Err(internal!("Term適用の元実引数数が違う").into());
                }
                if self.evaluation(graph, children[0])?.2.is_none() {
                    return Ok(None);
                }
                let original =
                    self.analyze_source(graph, span, self.expression_bindings(graph, source)?)?;
                if original.known_value.is_some() || original.affine.is_some() {
                    return Ok(None);
                }
                // 有限な未知条件を持つ元の問いは、各整合補完内の実分析へ判断を渡す。
                if self.current_context(graph).case.is_none()
                    && !self.completion_slots(graph, children)?.0.is_empty()
                {
                    return Ok(None);
                }
                if let Some(v) = &original.symbolic {
                    if !v.unsupported(&self.control)? {
                        return Ok(None);
                    }
                } else if !matches!(law.expr_type(id), Some(Type::Z | Type::Q | Type::Bool))
                    && !numeric::is_numeric_type(
                        law.expr_type(id).ok_or(internal!("Term戻り型がない"))?,
                        &self.control,
                    )?
                {
                    return Ok(None);
                }
                types.push(
                    law.expr_type(*callee)
                        .ok_or(internal!("Term callee型がない"))?
                        .clone(),
                );
                for arg in args {
                    types.push(
                        law.expr_type(*arg)
                            .ok_or(internal!("Term実引数型がない"))?
                            .clone(),
                    )
                }
                "Z/Q affine normalization over the original Term arguments"
            }
            _ => return Ok(None),
        };
        let bindings = self.expression_bindings(graph, source)?;
        let analysis = self.analyze_source(graph, span, bindings)?;
        if analysis.known_value.is_some() || analysis.affine.is_some() {
            return Ok(None);
        }
        let request = graph
            .requests
            .get(self.current_context(graph).request)
            .ok_or(internal!("Term算法の元Requestがない"))?;
        Ok(Some(Reason {
            kind: ReasonKind::UnsupportedAlgorithm {
                question: request.kind,
                operand_types: types,
                method: method.into(),
            },
            request: request.id.clone(),
            dependencies: vec![source],
            missing: vec![],
            location: Some(Location::Law { span }),
        }))
    }
    fn iteration_syntax(
        &self,
        id: usize,
    ) -> Result<(Option<usize>, Vec<usize>), ValidationFailure> {
        match self.indexes.inputs.law().exprs()[id].kind {
            ExprKind::Comprehension {
                domain,
                elem,
                filter,
                ..
            } => Ok((Some(domain), std::iter::once(elem).chain(filter).collect())),
            ExprKind::Quant { .. } => {
                let spec = quantifier::spec(self.indexes.inputs.law(), id, &self.control)?;
                Ok((spec.domain, vec![spec.body]))
            }
            _ => Err(internal!("反復元が内包/In量化でない").into()),
        }
    }
    pub(super) fn current_context(&self, graph: &Graph) -> super::call::Context {
        self.state.context.get().unwrap_or(graph.active)
    }
    /// raw producer共通の形・既出参照・Context・実Fact検査。
    /// 内部生成のprivate commitはこの再検査を呼ばない。
    fn validate_node_inputs(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(), ValidationFailure> {
        // 保存済みnodeの再検査も、Graph.push時の表現検査を前提にしない。
        // 不正な重複Set/Mapを数学的等値で比較する前に形・型を確認する。
        if let Some(value) = node.scalar_payload() {
            data::check(value, self.indexes.inputs.law(), &self.control)?;
        }
        if let Some(Payload::Evaluation {
            value: Some(value), ..
        }) = &node.payload
        {
            if value.0 >= limit {
                return Err(internal!("Evaluationの通常値が未出である").into());
            }
            data::check(
                graph.scalar(*value)?,
                self.indexes.inputs.law(),
                &self.control,
            )?;
        }
        for (index, quantifier) in node.scope.quantifiers.iter().enumerate() {
            self.tick()?;
            if node.scope.quantifiers[..index].contains(quantifier) {
                return Err(internal!("Scopeに同じ実量化descriptorが重複する").into());
            }
        }
        for reference in node
            .arguments
            .iter()
            .chain(&node.evidence)
            .copied()
            .chain(node.scope.quantifiers.iter().filter_map(|q| q.domain))
        {
            self.tick()?;
            if reference.0 >= limit {
                return Err(internal!("nodeの元依存/証拠/量化域が既出でない").into());
            }
            graph.get(reference)?;
        }
        let context = self.current_context(graph);
        if let Some(index) = context.iteration {
            let iteration = graph
                .iterations
                .get(index)
                .ok_or(internal!("nodeの反復がない"))?;
            if iteration.caller.case != context.case
                || iteration.caller.instance != context.instance
                || iteration.caller.request != context.request
                || iteration.caller.frame != context.frame
                || iteration
                    .caller
                    .iteration
                    .is_some_and(|parent| parent >= index)
            {
                return Err(internal!("反復の親Contextが違う").into());
            }
            self.iteration_input(graph, index)?;
            let own_span = match &node.payload {
                Some(Payload::Expression {
                    location: Location::Law { span },
                    ..
                }) => Some(*span),
                Some(Payload::Evaluation { expression, .. }) => {
                    Some(self.expression_span(graph, *expression)?)
                }
                _ => match &node.rule {
                    Rule::Input {
                        kind: "law",
                        location: Location::Law { span },
                    } => Some(*span),
                    _ => None,
                },
            };
            if let Some(span) = own_span {
                let comp_span = self.expression_span(graph, iteration.source)?;
                let (_, bodies) = self.iteration_syntax(
                    *self
                        .indexes
                        .inputs
                        .law()
                        .program()
                        .expressions
                        .get(&comp_span)
                        .ok_or(internal!("反復元ASTがない"))?,
                )?;
                if !bodies.into_iter().any(|child| {
                    let body = self.indexes.inputs.law().exprs()[child].span;
                    body.0 <= span.0 && span.1 <= body.1
                }) {
                    return Err(internal!("反復nodeの元出現がfilter/elem外にある").into());
                }
            }
        }
        if let Some(index) = context.instance {
            let record = graph
                .instances
                .get(index)
                .ok_or(internal!("nodeの実instanceがない"))?;
            if record.caller.request != context.request || record.caller.instance.is_some() {
                return Err(internal!("nodeの実instance Requestが違う").into());
            }
        }
        if !graph.requests.is_empty() && graph.requests.get(context.request).is_none() {
            return Err(internal!("nodeの元Requestがない").into());
        }
        if let Some(frame) = context.frame
            && graph
                .frames
                .get(frame)
                .ok_or(internal!("node frameがない"))?
                .caller
                .request
                != context.request
        {
            return Err(internal!("nodeのRequestがcall元と違う").into());
        }
        if let Some(frame) = context.frame
            && graph
                .frames
                .get(frame)
                .ok_or(internal!("node frameがない"))?
                .caller
                .instance
                != context.instance
        {
            return Err(internal!("nodeの実instanceがcall元と違う").into());
        }
        if let Some(frame) = context.frame
            && graph
                .frames
                .get(frame)
                .ok_or(internal!("node frameがない"))?
                .caller
                .case
                != context.case
        {
            return Err(internal!("nodeの補完がcall元と違う").into());
        }
        if let Some(instance) = context.instance
            && graph
                .instances
                .get(instance)
                .ok_or(internal!("node instanceがない"))?
                .caller
                .case
                != context.case
        {
            return Err(internal!("nodeの補完がinstance元と違う").into());
        }
        self.validate_node_support(node)?;
        for reason in &node.reasons {
            self.tick()?;
            for f in &reason.missing {
                self.tick()?;
                self.fact(f)?;
                self.tick()?;
            }
            self.tick()?;
        }
        Ok(())
    }
    fn validate_in_context(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
        domain: Option<DomainEnumeration<'_>>,
    ) -> Result<(), ValidationFailure> {
        self.tick()?;
        if self.validate_owned_binding(graph, node, limit)? {
            return Ok(());
        }
        if self.validate_projection_check(graph, node, limit)? {
            return Ok(());
        }
        self.validate_node_inputs(graph, node, limit)?;
        if self.validate_owned_call_condition_node(graph, node, limit)? {
            return Ok(());
        }
        if let Some(Payload::Evaluation {
            expression, parts, ..
        }) = &node.payload
            && parts.len() == 1
            && self.validate_failed_owned_call(
                graph,
                node,
                *expression,
                &parts[0].children,
                limit,
            )?
        {
            return Ok(());
        }
        if let Some(Payload::Evaluation { expression, .. }) = &node.payload {
            let application = node
                .arguments
                .first()
                .is_some_and(|r| matches!(graph.get(*r).map(|n| &n.ty), Ok(NodeType::LawInstance)));
            if !application {
                if let Some(Payload::Expression {
                    location: Location::Law { span },
                    ..
                }) = &graph.get(*expression)?.payload
                {
                    if let Some(index) = self.current_context(graph).instance {
                        if !self.native_law_source_allowed(graph, index, *span)?
                            || self.finite_family_skipped_source_ref(graph, *expression)?
                        {
                            return Err(internal!(
                                "非適用native Lawのbodyを通常/全域評価へ昇格できない"
                            )
                            .into());
                        }
                    }
                }
            }
        }
        if self.validate_universal_node(graph, node, limit)? {
            return Ok(());
        }
        if self.validate_path_condition_node(graph, node, limit)? {
            return Ok(());
        }
        if self.validate_map_condition_node(graph, node, limit)? {
            return Ok(());
        }
        if self.finite_view_input(graph, node)? {
            let context = self.current_context(graph);
            if context.frame.is_some()
                || context.iteration.is_some()
                || context.instance.is_some()
                || context.case.is_some()
            {
                return Err(internal!("有限view parameter producerが元root Contextにない").into());
            }
            return Ok(());
        }
        if self.validate_completion_node(graph, node, limit)? {
            return Ok(());
        }
        if self.validate_family_node(graph, node, limit)? {
            return Ok(());
        }
        self.validate_native_node_with_domain(graph, node, limit, domain)
    }
    fn validate_native_node(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(), ValidationFailure> {
        self.validate_native_node_with_domain(graph, node, limit, None)
    }
    fn validate_native_node_with_domain(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
        domain: Option<DomainEnumeration<'_>>,
    ) -> Result<(), ValidationFailure> {
        // 専用全域/補完のdispatchから、従来payloadの大きな局所値を分離する。
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || match &node.payload {
            Some(Payload::Scalar(_)) => self.validate_native_scalar(graph, node, limit, domain),
            Some(
                Payload::Expression { .. }
                | Payload::Transform { .. }
                | Payload::LawInstance { .. },
            ) => self.validate_native_source(graph, node, limit),
            Some(Payload::Evaluation { .. }) => self.validate_native_evaluation(graph, node, limit),
            _ => self.validate_native_evidence(graph, node, limit),
        })
    }
    fn validate_native_scalar(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
        domain: Option<DomainEnumeration<'_>>,
    ) -> Result<(), ValidationFailure> {
        if let Some(scalar) = node.scalar_payload() {
            data::check(scalar, self.indexes.inputs.law(), &self.control)?;
            if matches!(node.rule, Rule::Projection(_)) {
                return self.validate_answer_projection_node(graph, node, limit);
            }
            if self.validate_term_presentation_node(graph, node, limit)? {
                return Ok(());
            }
            self.validate_term_comparison_value(graph, node, limit)?;
            match &node.rule {
                Rule::Construction("object_field") => {
                    self.object_field_support(graph, node, limit)?;
                }
                Rule::Input {
                    kind: "subject",
                    location: Location::ArchMap { pointer, .. },
                } => {
                    let Scalar::Subject {
                        snapshot,
                        subject,
                        entity,
                    } = scalar
                    else {
                        return Err(internal!("subject leaf の値が参照でない").into());
                    };
                    let s = self.indexes.subject(snapshot, subject)?;
                    if pointer != &s.pointer || entity != &s.ty {
                        return Err(internal!("subject leaf が原入力に合わない").into());
                    }
                }
                Rule::Input {
                    kind: "atom",
                    location: Location::ArchMap { pointer, .. },
                } => {
                    let mut found = false;
                    for f in &node.support.materialize(&self.control)? {
                        self.tick()?;
                        if f.atom.is_some() {
                            let subject = self.indexes.subject(&f.snapshot, &f.subject)?;
                            let field = self.indexes.field(
                                &self.state,
                                &subject.snapshot,
                                &subject.id,
                                f.field.as_ref().ok_or(internal!("atom field がない"))?,
                            )?;
                            if let Slot::Known { pointer: p, .. } = &field.slot
                                && p == pointer
                                && self.indexes.observed_scalar(field, &self.control)?.as_ref()
                                    == Some(scalar)
                            {
                                found = true;
                            }
                        }
                        self.tick()?;
                    }
                    if !found {
                        return Err(internal!("Atom 値が元 slot に合わない").into());
                    }
                    self.call_field_source(graph, node, limit)?;
                }
                Rule::Input {
                    kind: "law",
                    location: Location::Law { span },
                } => {
                    let law = self.indexes.inputs.law();
                    let id = self
                        .indexes
                        .inputs
                        .law()
                        .program()
                        .expressions
                        .get(span)
                        .copied();
                    if id.is_some_and(|id| law.expr_type(id) != Some(&scalar.ty())) {
                        return Err(internal!("導出値が元式の型に合わない").into());
                    }
                    let computed = if self.chain_field_occurrence(*span)?.is_some() {
                        self.chain_field_source_analysis(graph, node, limit)?.0
                    } else if let Some(id) = id {
                        match &law.exprs()[id].kind {
                            ExprKind::Family { .. } => self
                                .owned_family_scalar_analysis(graph, node, limit)?
                                .known_value
                                .ok_or(internal!("所属族の元集合が確定しない"))?,
                            ExprKind::Quant { .. } => self
                                .quant_scalar(graph, node, limit)?
                                .known_value
                                .ok_or(internal!("量化値が確定しない"))?,
                            ExprKind::Comprehension { .. } => self
                                .comprehension_source_analysis(graph, node, limit)?
                                .known_value
                                .ok_or(internal!("内包値が確定しない"))?,
                            ExprKind::Call { .. } if self.named_view(id)?.is_some() => self
                                .call_source_analysis(graph, node, limit)?
                                .known_value
                                .ok_or(internal!("call結果が確定しない"))?,
                            ExprKind::Let { .. } | ExprKind::If { .. } | ExprKind::Match { .. } => {
                                self.lexical_source_analysis(graph, node, limit)?
                                    .known_value
                                    .ok_or(internal!("let/if 値が全補完で確定しない"))?
                            }
                            ExprKind::Binary { op, .. } if is_boolean_binary(*op) => self
                                .logic_source_analysis(graph, node, limit)?
                                .known_value
                                .ok_or(internal!("Bool 論理値が全補完で確定しない"))?,
                            ExprKind::Unary { op: UnOp::Not, .. } => self
                                .logic_source_analysis(graph, node, limit)?
                                .known_value
                                .ok_or(internal!("Bool 否定値が確定しない"))?,
                            ExprKind::Dotted(_)
                                if data::expression(law, id, &self.control)?.is_none() =>
                            {
                                self.lexical_source_analysis(graph, node, limit)?
                                    .known_value
                                    .ok_or(internal!("pattern値が確定しない"))?
                            }
                            ExprKind::Dotted(_)
                            | ExprKind::Int(_)
                            | ExprKind::Bool(_)
                            | ExprKind::Binary { .. }
                            | ExprKind::Fn { .. }
                            | ExprKind::Tuple(_)
                            | ExprKind::ListLit { .. }
                            | ExprKind::SetLit { .. }
                            | ExprKind::None(_)
                            | ExprKind::Some(_)
                            | ExprKind::Unit
                            | ExprKind::Str(_)
                            | ExprKind::Index { .. }
                            | ExprKind::Call { .. }
                            | ExprKind::Unary { op: UnOp::Neg, .. } => self
                                .scalar_source_analysis(graph, node, limit)?
                                .known_value
                                .ok_or(internal!("元 Source で生成値が確定しない"))?,
                            _ => return Err(internal!("元式に対する値検査がない").into()),
                        }
                    } else {
                        self.lexical_source_analysis(graph, node, limit)?
                            .known_value
                            .ok_or(internal!("pattern fragment値がない"))?
                    };
                    if &computed != scalar {
                        return Err(internal!("生成算術が元式に合わない").into());
                    }
                }
                // scalar_support below checks the full Domain member claim,
                // including its value, origin, scope and support, once.
                Rule::Construction("domain") => {}
                Rule::Construction("evidence") => {
                    self.quant_counter_parts(graph, node, limit)?;
                    if scalar != &Scalar::Bool(true)
                        || node.scope != graph.get(node.arguments[2])?.scope
                        || !node.support.is_empty(&self.control)?
                    {
                        return Err(internal!("量化のtrue要求値が違う").into());
                    }
                }
                Rule::Construction("proposition")
                    if scalar == &Scalar::Bool(true) && node.arguments.len() == 1 =>
                {
                    graph.expect(node.arguments[0], &NodeType::LawInstance)?
                }
                Rule::Construction("evaluation") if matches!(scalar, Scalar::Bool(_)) => {
                    if node.arguments.len() != 2 {
                        return Err(internal!("含意値の構成入力数が違う").into());
                    }
                    let instance = node.arguments[0];
                    let expression = node.arguments[1];
                    let expected = self.conditional_value(graph, instance, expression)?;
                    if expected.map(Scalar::Bool).as_ref() != Some(scalar) {
                        return Err(
                            internal!("条件付き Law 値が元 guard/body の全補完と違う").into()
                        );
                    }
                    let (body, guard) = self.application_at(graph, instance)?;
                    if node.scope != self.application_context(graph, body, guard)?.1 {
                        return Err(internal!("含意 Scalar の範囲が元 Law 適用と違う").into());
                    }
                }
                Rule::Construction("evaluation") => {
                    self.residual_source_analysis(graph, node, limit)?;
                }
                _ => return Err(internal!("値 leaf の導出規則がない").into()),
            }
            let support = self.scalar_support(graph, node, limit, domain)?;
            if !node.support.same_facts(&support, &self.control)? {
                return Err(internal!("値の支持が元入力・実引数の完全な集合と違う").into());
            }
        }
        self.tick()?;
        Ok(())
    }
    fn validate_native_source(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(), ValidationFailure> {
        if let Some(Payload::Expression {
            location: Location::Law { span },
            parameters,
            ..
        }) = &node.payload
        {
            if !matches!(&node.rule, Rule::Input {kind: "law", location: Location::Law {span: actual}} if actual == span)
                || !node.support.is_empty(&self.control)?
                || !node.evidence.is_empty()
                || !node.reasons.is_empty()
                || node.judgment.is_some()
            {
                return Err(internal!("元Sourceの規則・支持・証拠が違う").into());
            }
            if let Some(Payload::Expression { bindings, .. }) = &node.payload
                && node.arguments != self.source_arguments(graph, *span, bindings)?
            {
                return Err(internal!("Sourceの元束縛・call実引数辺が違う").into());
            }
            // この観測経路は元宣言parameterを全て明示束縛する。内部のlet名や
            // 欠測slotを自由parameterとして持ち込むことはできない。
            if !parameters.is_empty() {
                return Err(internal!("全明示束縛の元 Source に自由parameterがある").into());
            }
            let bytes = self.indexes.inputs.sources().law().bytes();
            if span.0 >= span.1 || bytes.get(span.0..span.1).is_none() {
                return Err(internal!("元 byte span の外").into());
            }
            let actual = self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(span)
                .map(|&id| (id, &self.indexes.inputs.law().exprs()[id]));
            if let Some((id, _)) = actual {
                let NodeType::Expression(ty) = &node.ty else {
                    return Err(internal!("式の型").into());
                };
                if self.indexes.inputs.law().expr_type(id) != Some(ty) {
                    return Err(internal!("Expression の型が元 AST に合わない").into());
                }
            } else {
                let (id, count) = self
                    .dotted_prefix(*span)?
                    .ok_or(internal!("元ASTにない式prefix"))?;
                let prefixes = self.dotted_prefixes(id)?;
                if prefixes[count - 1].0 != *span
                    || node.ty != NodeType::Expression(prefixes[count - 1].1.clone())
                {
                    return Err(internal!("fragmentの型が元Dotted prefixと違う").into());
                }
            }
        }
        if let Some(Payload::Expression {
            location: Location::Law { span },
            bindings,
            ..
        }) = &node.payload
            && node.scope != self.source_scope(graph, *span, bindings)?
        {
            return Err(internal!("Expression の範囲が元宣言・入力と違う").into());
        }
        if matches!(&node.payload, Some(Payload::Transform { .. })) {
            self.transform_scope(graph, node, limit)?;
        }
        if let Some(Payload::LawInstance {
            name,
            role,
            bindings,
            guard,
            body,
            occurrence,
        }) = &node.payload
        {
            use archsig_input::law::{ast::Role, model::Signature};
            let d = self
                .indexes
                .inputs
                .law()
                .declarations()
                .get(name)
                .ok_or(internal!("LawInstance の宣言がない"))?;
            let Signature::Law {
                role: r,
                params,
                guard: g,
                body: b,
            } = &d.signature
            else {
                return Err(internal!("LawInstance が Law でない").into());
            };
            if role
                != &match r {
                    Role::Required => "required",
                    Role::Optional => "optional",
                }
                || occurrence != &(Location::Law { span: d.span })
            {
                return Err(internal!("LawInstance の宣言 metadata 不一致").into());
            }
            if params.len() != bindings.len() {
                return Err(internal!("LawInstance の未束縛 parameter").into());
            }
            for (p, b) in params.iter().zip(bindings) {
                self.tick()?;
                if p.name != b.name || p.ty.erase() != b.ty {
                    return Err(internal!("LawInstance の束縛署名不一致").into());
                }
                self.tick()?;
            }
            self.source_matches(graph, *body, *b)?;
            match (guard, g) {
                (Some(v), Some(e)) => self.source_matches(graph, *v, *e)?,
                (None, None) => {}
                _ => return Err(internal!("guard の出現不一致").into()),
            }
            self.application(graph, node)?;
        }
        self.tick()?;
        Ok(())
    }
    fn validate_native_evaluation(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(), ValidationFailure> {
        if let Some(Payload::Evaluation {
            expression,
            bindings,
            parts,
            value,
            applicability,
            ..
        }) = &node.payload
        {
            let application = node
                .arguments
                .first()
                .copied()
                .filter(|r| matches!(graph.get(*r).map(|n| &n.ty), Ok(NodeType::LawInstance)));
            if let Some(instance) = application {
                self.validate_law_evaluation(graph, node, instance)?;
            } else {
                if let Some(index) = self.current_context(graph).instance {
                    let span = self.expression_span(graph, *expression)?;
                    if !self.native_law_source_allowed(graph, index, span)? {
                        return Err(
                            internal!("未成立guardのnative Law body評価を保持できない").into()
                        );
                    }
                }
                if *applicability != "applicable" {
                    return Err(internal!("通常式の評価に Law の適用判定を付けている").into());
                }
                if self.validate_type_binder_evaluation(graph, node, limit)? {
                    return Ok(());
                }
                if self.validate_quant_evaluation(graph, node, limit)? {
                    return Ok(());
                }
                if self.validate_comprehension_evaluation(graph, node, limit)? {
                    return Ok(());
                }
                if self.validate_call_evaluation(graph, node, limit)? {
                    return Ok(());
                }
                if self.validate_owned_family_evaluation(graph, node, limit)? {
                    return Ok(());
                }
                let span = self.expression_span(graph, *expression)?;
                let source_bindings = self.expression_bindings(graph, *expression)?;
                if graph.context_at(expression.0) != self.current_context(graph)
                    || source_bindings != bindings
                    || parts.len() != 1
                    || parts[0].location != (Location::Law { span })
                    || parts[0].value != *value
                {
                    return Err(internal!("Evaluation の原式・束縛・part が合わない").into());
                }
                let mut analysis = self.resolve_analysis(
                    graph,
                    self.analyze_source(graph, span, bindings)?,
                    &parts[0].children,
                )?;
                self.evaluation_missing_reasons(
                    graph,
                    node,
                    *expression,
                    &parts[0].children,
                    analysis.missing.as_ref(),
                )?;
                // 名前/括弧が再使用する値は元producerのScopeを保つ。
                // 子Evaluationの量化Scopeは、この使用位置の評価範囲である。
                if let Some(original) = self.reused_source_value(graph, span, bindings)? {
                    if *value != Some(original) || original.0 >= limit {
                        return Err(internal!("aliasの値が元ASTの実producerと違う").into());
                    }
                    self.validate_at(graph, graph.get(original)?, original.0)?;
                    analysis.scalar_scope = Some(graph.get(original)?.scope.clone());
                }
                let repaired_field = self.field_owner_span(span)?.is_some()
                    && value.is_some_and(|r| self.state.architecture_has_value(r));
                if repaired_field {
                    let r = value.ok_or(internal!("修復field値がない"))?;
                    analysis.scalar_scope = Some(graph.get(r)?.scope.clone());
                }
                let expected_scope = analysis.scope;
                if node.scope != expected_scope
                    || !graph
                        .get(*expression)?
                        .scope
                        .source_compatible(&expected_scope)
                {
                    return Err(internal!("Evaluation と元式の範囲が元入力と違う").into());
                }
                if !node.support.same_facts(&analysis.support, &self.control)? {
                    return Err(
                        internal!("Evaluation の支持が元 AST・原始事実の完全な集合と違う").into(),
                    );
                }
                let mut used_factors =
                    Vec::with_capacity(parts[0].children.len() + usize::from(value.is_some()));
                if let Some(reference) = value {
                    let expected = analysis
                        .scalar_scope
                        .as_ref()
                        .ok_or(internal!("元式に確定値の範囲がない"))?;
                    if &graph.get(*reference)?.scope != expected {
                        return Err(
                            internal!("評価値Scalarの範囲が元Source・束縛・originと違う").into(),
                        );
                    }
                    used_factors.push(graph.get(*reference)?.support.clone());
                }
                let expected_evidence = if let Some(value) = value {
                    graph.get(*value)?.evidence.as_slice()
                } else {
                    &[]
                };
                if node.evidence != expected_evidence {
                    return Err(internal!("通常Evaluationの証拠が元値と違う").into());
                }
                let children = &parts[0].children;
                for &child in children {
                    self.tick()?;
                    used_factors.push(graph.get(child)?.support.clone());
                    self.tick()?;
                }
                let path_support = self
                    .path_used_support(graph, *expression, &parts[0].children)?
                    .unwrap_or_default();
                let used_support = Support::sum(path_support, used_factors);
                if !node.support.same_facts(&used_support, &self.control)? {
                    return Err(
                        internal!("Evaluation の支持が使用した値・子評価の和集合と違う").into(),
                    );
                }
                let children = &parts[0].children;
                let ast = self
                    .indexes
                    .inputs
                    .law()
                    .program()
                    .expressions
                    .get(&span)
                    .map(|id| &self.indexes.inputs.law().exprs()[*id]);
                let generated_here = match ast.map(|e| &e.kind) {
                    Some(ExprKind::Dotted(parts)) => {
                        parts.len() > 1
                            || data::expression(
                                self.indexes.inputs.law(),
                                *self
                                    .indexes
                                    .inputs
                                    .law()
                                    .program()
                                    .expressions
                                    .get(&span)
                                    .ok_or(internal!("名元ASTがない"))?,
                                &self.control,
                            )?
                            .is_some()
                            || self.pattern_binding(span, &parts[0].name)?.is_some()
                            || self
                                .iteration_argument(graph, span, &parts[0].name, bindings)?
                                .is_some()
                    }
                    Some(
                        ExprKind::Int(_)
                        | ExprKind::Bool(_)
                        | ExprKind::Unary { .. }
                        | ExprKind::Binary { .. }
                        | ExprKind::Fn { .. }
                        | ExprKind::Tuple(_)
                        | ExprKind::ListLit { .. }
                        | ExprKind::SetLit { .. }
                        | ExprKind::None(_)
                        | ExprKind::Some(_)
                        | ExprKind::Unit
                        | ExprKind::Str(_)
                        | ExprKind::Index { .. }
                        | ExprKind::Let { .. }
                        | ExprKind::If { .. }
                        | ExprKind::Match { .. }
                        | ExprKind::Field { .. }
                        | ExprKind::Call { .. },
                    ) => true,
                    None => {
                        if self
                            .dotted_prefix(span)?
                            .is_some_and(|(_, count)| count > 1)
                        {
                            true
                        } else if let Some(name) = self.find_name_token(span)? {
                            self.pattern_binding(span, name)?.is_some()
                                || self
                                    .iteration_argument(graph, span, name, bindings)?
                                    .is_some()
                        } else {
                            false
                        }
                    }
                    _ => false,
                };
                // 修復fieldだけは選択Architectureの既出override値を読む。
                // 後続check_fieldが実owner・fieldから同じRefを要求する。
                if generated_here
                    && !repaired_field
                    && value.is_some_and(|reference| {
                        graph.context_at(reference.0) != self.current_context(graph)
                    })
                {
                    return Err(internal!("元式の生成Scalarが別call/Request frameに属する").into());
                }
                // literal/演算はこの出現で新しい値を作る。op・値・引数の一致だけで
                // 別 AST や固定構成に帰属を付け替えられないよう、生成規則も結ぶ。
                // Group/field/parameter は既存の子値・原始値を再利用するため区別する。
                if matches!(
                    ast.map(|e| &e.kind),
                    Some(
                        ExprKind::Int(_)
                            | ExprKind::Bool(_)
                            | ExprKind::Unary { .. }
                            | ExprKind::Binary { .. }
                            | ExprKind::Fn { .. }
                            | ExprKind::Tuple(_)
                            | ExprKind::ListLit { .. }
                            | ExprKind::SetLit { .. }
                            | ExprKind::None(_)
                            | ExprKind::Some(_)
                            | ExprKind::Unit
                            | ExprKind::Str(_)
                            | ExprKind::Index { .. }
                            | ExprKind::Call { .. }
                            | ExprKind::Let { .. }
                            | ExprKind::If { .. }
                            | ExprKind::Match { .. }
                    )
                ) && let Some(value) = value
                {
                    self.tick()?;
                    if !matches!(
                        &graph.get(*value)?.rule,
                        Rule::Input {
                            kind: "law",
                            location: Location::Law { span: source },
                        } if *source == span
                    ) {
                        return Err(
                            internal!("生成値の規則・元 Law 出現が評価元 AST と違う").into()
                        );
                    }
                    self.tick()?;
                }
                if generated_here
                    && ((ast.is_none() && self.find_name_token(span)?.is_some())
                        || matches!(ast.map(|e| &e.kind), Some(ExprKind::Dotted(parts)) if parts.len() == 1 || data::expression(self.indexes.inputs.law(), *self.indexes.inputs.law().program().expressions.get(&span).ok_or(internal!("名元ASTがない"))?, &self.control)?.is_some()))
                    && let Some(value) = value
                    && !matches!(&graph.get(*value)?.rule, Rule::Input { kind: "law", location: Location::Law { span: actual } } if *actual == span)
                {
                    return Err(internal!("constructor/binderの生成規則・元出現が違う").into());
                }
                let expected = match ast.map(|e| &e.kind) {
                    Some(ExprKind::Match { scrutinee, arms }) => {
                        let input = *children
                            .first()
                            .ok_or(internal!("match実scrutinee辺がない"))?;
                        let known = self
                            .evaluation(graph, input)?
                            .2
                            .map(|r| graph.scalar(r))
                            .transpose()?;
                        let id = *self
                            .indexes
                            .inputs
                            .law()
                            .program()
                            .expressions
                            .get(&span)
                            .ok_or(internal!("match元ASTがない"))?;
                        let mut spans = vec![self.indexes.inputs.law().exprs()[*scrutinee].span];
                        if let Some(arm) = self.select_match_arm(
                            graph,
                            id,
                            bindings,
                            known,
                            self.evaluation(graph, input)?.0,
                        )? {
                            spans.push(self.indexes.inputs.law().exprs()[arms[arm].body].span);
                        }
                        spans
                    }
                    Some(ExprKind::Let { value, body, .. }) => vec![
                        self.indexes.inputs.law().exprs()[*value].span,
                        self.indexes.inputs.law().exprs()[*body].span,
                    ],
                    Some(ExprKind::If {
                        cond,
                        then_branch,
                        else_branch,
                    }) => vec![
                        self.indexes.inputs.law().exprs()[*cond].span,
                        self.indexes.inputs.law().exprs()[*then_branch].span,
                        self.indexes.inputs.law().exprs()[*else_branch].span,
                    ],
                    Some(ExprKind::Dotted(_))
                        if data::expression(
                            self.indexes.inputs.law(),
                            *self
                                .indexes
                                .inputs
                                .law()
                                .program()
                                .expressions
                                .get(&span)
                                .ok_or(internal!("constructor元式がない"))?,
                            &self.control,
                        )?
                        .is_some() =>
                    {
                        vec![]
                    }
                    Some(ExprKind::Dotted(parts))
                        if parts.len() == 1
                            && self
                                .iteration_argument(graph, span, &parts[0].name, bindings)?
                                .is_some() =>
                    {
                        let (domain, _) = self
                            .iteration_argument(graph, span, &parts[0].name, bindings)?
                            .ok_or(internal!("反復domainがない"))?;
                        vec![self.expression_span(graph, self.evaluation(graph, domain)?.0)?]
                    }
                    Some(ExprKind::Dotted(parts))
                        if parts.len() == 1
                            && self.pattern_binding(span, &parts[0].name)?.is_some() =>
                    {
                        let (input, _) = self
                            .pattern_argument(graph, span, &parts[0].name, bindings)?
                            .ok_or(internal!("pattern引数がない"))?;
                        vec![self.expression_span(graph, self.evaluation(graph, input)?.0)?]
                    }
                    Some(ExprKind::Dotted(parts)) if parts.len() == 1 => self
                        .lexical_rhs(span, &parts[0].name)?
                        .map(|rhs| vec![self.indexes.inputs.law().exprs()[rhs].span])
                        .unwrap_or_default(),
                    Some(ExprKind::Binary { lhs, rhs, .. }) => vec![
                        self.indexes.inputs.law().exprs()[*lhs].span,
                        self.indexes.inputs.law().exprs()[*rhs].span,
                    ],
                    Some(ExprKind::Unary { operand, .. } | ExprKind::Group(operand)) => {
                        vec![self.indexes.inputs.law().exprs()[*operand].span]
                    }
                    Some(ExprKind::Field { base, .. }) => {
                        vec![self.indexes.inputs.law().exprs()[*base].span]
                    }
                    Some(
                        ExprKind::Fn { .. }
                        | ExprKind::Tuple(_)
                        | ExprKind::ListLit { .. }
                        | ExprKind::SetLit { .. }
                        | ExprKind::None(_)
                        | ExprKind::Some(_)
                        | ExprKind::Unit
                        | ExprKind::Str(_)
                        | ExprKind::Index { .. }
                        | ExprKind::Call { .. },
                    ) => {
                        let id = *self
                            .indexes
                            .inputs
                            .law()
                            .program()
                            .expressions
                            .get(&span)
                            .ok_or(internal!("数値構成の元式がない"))?;
                        let mut spans = Vec::new();
                        for child in self
                            .composite_children(id)?
                            .ok_or(internal!("数値構成の子がない"))?
                        {
                            self.tick()?;
                            spans.push(self.indexes.inputs.law().exprs()[child].span);
                            self.tick()?;
                        }
                        spans
                    }
                    Some(ExprKind::Dotted(parts)) if parts.len() > 1 => {
                        vec![(parts[0].span.0, parts[parts.len() - 2].span.1)]
                    }
                    None => {
                        if let Some((id, count)) = self.dotted_prefix(span)?
                            && count > 1
                        {
                            let ExprKind::Dotted(parts) =
                                &self.indexes.inputs.law().exprs()[id].kind
                            else {
                                unreachable!()
                            };
                            vec![(parts[0].span.0, parts[count - 2].span.1)]
                        } else {
                            let token = std::str::from_utf8(
                                &self.indexes.inputs.sources().law().bytes()[span.0..span.1],
                            )
                            .map_err(|_| internal!("lexical token がUTF8でない"))?;
                            if let Some((input, _)) =
                                self.iteration_argument(graph, span, token, bindings)?
                            {
                                vec![self.expression_span(graph, self.evaluation(graph, input)?.0)?]
                            } else if let Some((input, _)) =
                                self.pattern_argument(graph, span, token, bindings)?
                            {
                                vec![self.expression_span(graph, self.evaluation(graph, input)?.0)?]
                            } else {
                                self.lexical_rhs(span, token)?
                                    .map(|rhs| vec![self.indexes.inputs.law().exprs()[rhs].span])
                                    .unwrap_or_default()
                            }
                        }
                    }
                    _ => vec![],
                };
                let iteration_parameter = if let Some(name) = self.find_name_token(span)? {
                    self.iteration_argument(graph, span, name, bindings)?
                        .map(|(domain, _)| domain)
                } else {
                    None
                };
                let lexical_parameter = if let Some(name) = self.find_name_token(span)? {
                    if let Some((input, _)) = self.pattern_argument(graph, span, name, bindings)? {
                        Some(input)
                    } else {
                        self.lexical_argument(graph, span, name, bindings)?
                    }
                } else {
                    None
                };
                let parameter = if expected.is_empty() {
                    #[cfg(test)]
                    let previous_name_context = self
                        .state
                        .optional_name_context
                        .scoped(Some(self.current_context(graph)));
                    let name = self.find_name_token(span);
                    #[cfg(test)]
                    previous_name_context.restore();
                    let name = name?;
                    name.map(|name| self.call_parameter(graph, name))
                        .transpose()?
                        .flatten()
                } else {
                    None
                };
                let expected = if let Some(argument) = parameter {
                    vec![self.expression_span(graph, self.evaluation(graph, argument)?.0)?]
                } else {
                    expected
                };
                if iteration_parameter.is_some() && children.first().copied() != iteration_parameter
                {
                    return Err(internal!("反復名の実domain Evaluationが違う").into());
                }
                if parameter.is_some() && children.first().copied() != parameter {
                    return Err(internal!("callee parameterの実引数Evaluationが違う").into());
                }
                if lexical_parameter.is_some() && children.first().copied() != lexical_parameter {
                    return Err(internal!("lexical名の元実Evaluationが違う").into());
                }
                if children.len() != expected.len() {
                    return Err(internal!("元 AST と子 Evaluation の個数不一致").into());
                }
                let mut child_values = Vec::new();
                for (&child, expected_span) in children.iter().zip(expected) {
                    self.tick()?;
                    let (e, b, v) = self.evaluation(graph, child)?;
                    if self.expression_span(graph, e)? != expected_span
                        || ((parameter.is_none()
                            && iteration_parameter.is_none()
                            && lexical_parameter.is_none())
                            && (b != bindings
                                || graph.context_at(child.0) != self.current_context(graph)))
                    {
                        return Err(internal!("元 AST の子出現・束縛不一致").into());
                    }
                    child_values.push(v);
                    self.tick()?;
                }
                if !matches!(ast.map(|e| &e.kind), Some(ExprKind::Binary { .. }))
                    && parts[0].residual.is_some()
                {
                    return Err(internal!("比較以外の式に残差がある").into());
                }
                let failed = analysis.condition_pending
                    || self
                        .evaluation_child_reasons(graph, *expression, children)?
                        .iter()
                        .any(|r| matches!(r.kind, ReasonKind::ConditionFailed { .. }));
                if failed {
                    let NodeType::Expression(ty) = &graph.get(*expression)?.ty else {
                        return Err(internal!("不成立構成の元Source型が違う").into());
                    };
                    let expected: Vec<_> = std::iter::once(*expression)
                        .chain(children.iter().copied())
                        .collect();
                    if value.is_some()
                        || analysis.known_value.is_some()
                        || parts[0].residual.is_some()
                        || node.ty != NodeType::Evaluation(ty.clone())
                        || node.arguments != expected
                        || !matches!(node.rule, Rule::Construction("evaluation"))
                        || !node.evidence.is_empty()
                        || node.judgment.is_some()
                    {
                        return Err(
                            internal!("不成立構成を使う元式に通常値・別の型・辺がある").into()
                        );
                    }
                    self.tick()?;
                    return Ok(());
                }
                match ast.map(|e| &e.kind) {
                    Some(ExprKind::Match { .. }) => {
                        let known = child_values
                            .get(1)
                            .copied()
                            .flatten()
                            .map(|r| graph.scalar(r).cloned())
                            .transpose()?;
                        match (known, value) {
                            (Some(expected), Some(result))
                                if graph.scalar(*result)? == &expected
                                    && graph.get(*result)?.arguments == *children => {}
                            (None, None) => {}
                            _ => {
                                return Err(
                                    internal!("match元scrutinee・選択arm・結果辺が違う").into()
                                );
                            }
                        }
                    }
                    Some(ExprKind::Let { .. } | ExprKind::If { .. }) => {
                        let known = match ast.map(|e| &e.kind) {
                            Some(ExprKind::Let { .. }) => child_values[1]
                                .map(|r| graph.scalar(r).cloned())
                                .transpose()?,
                            _ => conditional_branch(
                                child_values[0].map(|r| graph.scalar(r)).transpose()?,
                                child_values[1].map(|r| graph.scalar(r)).transpose()?,
                                child_values[2].map(|r| graph.scalar(r)).transpose()?,
                                self.indexes.inputs.law(),
                                &self.control,
                            )?,
                        };
                        match (known, value) {
                            (Some(expected), Some(result))
                                if graph.scalar(*result)? == &expected
                                    && graph.get(*result)?.arguments == *children => {}
                            (None, None) => {}
                            _ => {
                                return Err(
                                    internal!("let/if の元子・確定結果・構成引数が違う").into()
                                );
                            }
                        }
                    }
                    Some(ExprKind::Int(n)) => {
                        let ty = self
                            .indexes
                            .inputs
                            .law()
                            .expr_type(
                                *self
                                    .indexes
                                    .inputs
                                    .law()
                                    .program()
                                    .expressions
                                    .get(&span)
                                    .ok_or(internal!("literal元式がない"))?,
                            )
                            .ok_or(internal!("literal型がない"))?;
                        let expected = numeric::literal(n, ty, &self.control)?;
                        if value.map(|r| graph.scalar(r)).transpose()? != Some(&expected) {
                            return Err(internal!("整数 literal の評価値が元 AST と違う").into());
                        }
                    }
                    Some(ExprKind::Bool(b)) => {
                        if value.map(|r| graph.scalar(r)).transpose()? != Some(&Scalar::Bool(*b)) {
                            return Err(internal!("Bool literal の評価値が元 AST と違う").into());
                        }
                    }
                    Some(ExprKind::Binary { op, lhs, .. }) => {
                        let pair = child_values[0].zip(child_values[1]);
                        let computed = partial_binary(
                            *op,
                            child_values[0].map(|r| graph.scalar(r)).transpose()?,
                            child_values[1].map(|r| graph.scalar(r)).transpose()?,
                            self.indexes.inputs.law(),
                            span,
                            &self.control,
                        )?;
                        let affine_constant = computed.is_none()
                            && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                            && numeric::is_numeric_type(
                                self.indexes
                                    .inputs
                                    .law()
                                    .expr_type(*lhs)
                                    .ok_or(internal!("数値演算の元型がない"))?,
                                &self.control,
                            )?;
                        let affine_comparison = computed.is_none()
                            && matches!(op, BinOp::Eq | BinOp::Ne)
                            && numeric::is_numeric_type(
                                self.indexes
                                    .inputs
                                    .law()
                                    .expr_type(*lhs)
                                    .ok_or(internal!("比較の元型がない"))?,
                                &self.control,
                            )?
                            && analysis.known_value.is_some();
                        let computed = if affine_constant || affine_comparison {
                            analysis.known_value.clone()
                        } else {
                            computed
                        };
                        match (computed, *value) {
                            (Some(expected), Some(result)) => {
                                let arguments = if affine_comparison {
                                    let result_node = graph.get(result)?;
                                    self.affine_comparison_source_analysis(
                                        graph,
                                        result_node,
                                        result.0,
                                    )?;
                                    if result_node.arguments[..3]
                                        != [*expression, children[0], children[1]]
                                    {
                                        return Err(internal!(
                                            "アフィン比較Boolの元Source・実左右が親評価と違う"
                                        )
                                        .into());
                                    }
                                    result_node.arguments.clone()
                                } else if affine_constant {
                                    let mut arguments = vec![*expression];
                                    arguments.extend(children.iter().copied());
                                    self.affine_source_analysis(
                                        graph,
                                        graph.get(result)?,
                                        result.0,
                                    )?;
                                    arguments
                                } else if is_boolean_binary(*op) {
                                    vec![children[0], children[1]]
                                } else {
                                    let (left, right) =
                                        pair.ok_or(internal!("二項演算の既知左右がない"))?;
                                    vec![left, right]
                                };
                                for reference in &graph.get(result)?.evidence {
                                    if matches!(
                                        graph.get(*reference)?.payload,
                                        Some(
                                            Payload::TermComparison { .. }
                                                | Payload::TermCounterexample { .. }
                                        )
                                    ) && graph.get(*reference)?.arguments.get(..3)
                                        != Some(&[*expression, children[0], children[1]][..])
                                    {
                                        return Err(
                                            internal!("Term比較証拠が親の元実左右と違う").into()
                                        );
                                    }
                                }
                                if graph.scalar(result)? != &expected
                                    || graph.get(result)?.arguments != arguments
                                {
                                    return Err(
                                        internal!("生成演算値の元左右・演算結果が違う").into()
                                    );
                                }
                            }
                            (None, None) => {}
                            _ => {
                                return Err(
                                    internal!("部分既知の元演算と結果値の有無が違う").into()
                                );
                            }
                        }
                        match (op, pair, parts[0].residual) {
                            (BinOp::Eq | BinOp::Ne, _, Some(residual)) if affine_comparison => {
                                let result =
                                    value.ok_or(internal!("アフィン比較のBool値がない"))?;
                                if graph.get(result)?.arguments[4] != residual {
                                    return Err(internal!(
                                        "アフィン比較のpart残差が実差導出と違う"
                                    )
                                    .into());
                                }
                                self.validate_at(graph, graph.get(residual)?, residual.0)?;
                            }
                            (BinOp::Eq | BinOp::Ne, _, None) if affine_comparison => {
                                return Err(internal!("アフィン比較の型付き残差がない").into());
                            }
                            (BinOp::Eq, Some((left, right)), residual)
                                if numeric::is_numeric_type(
                                    self.indexes
                                        .inputs
                                        .law()
                                        .expr_type(*lhs)
                                        .ok_or(internal!("数値等号の型がない"))?,
                                    &self.control,
                                )? =>
                            {
                                let residual =
                                    residual.ok_or(internal!("既知 数値等号の残差がない"))?;
                                let ty = self
                                    .indexes
                                    .inputs
                                    .law()
                                    .expr_type(*lhs)
                                    .ok_or(internal!("数値等号の型がない"))?;
                                graph.expect(residual, &NodeType::Value(ty.clone()))?;
                                if !matches!(
                                    graph.get(residual)?.rule,
                                    Rule::Construction("evaluation")
                                ) {
                                    return Err(internal!("数値等号残差の生成規則が違う").into());
                                }
                                if graph.get(residual)?.scope != expected_scope {
                                    return Err(internal!(
                                        "数値等号残差Scalarの範囲が元等式と違う"
                                    )
                                    .into());
                                }
                                let difference = numeric::binary(
                                    BinOp::Sub,
                                    graph.scalar(left)?,
                                    graph.scalar(right)?,
                                    &self.control,
                                )?;
                                if graph.scalar(residual)? != &difference
                                    || graph.get(residual)?.arguments != [left, right]
                                {
                                    return Err(internal!(
                                        "数値等号の残差が元左右の正確な差でない"
                                    )
                                    .into());
                                }
                                self.validate_at(graph, graph.get(residual)?, residual.0)?;
                            }
                            (_, _, None) => {}
                            _ => {
                                return Err(
                                    internal!("数値等号の既知左右以外に整数残差がある").into()
                                );
                            }
                        }
                    }
                    Some(
                        ExprKind::Fn { .. }
                        | ExprKind::Tuple(_)
                        | ExprKind::ListLit { .. }
                        | ExprKind::SetLit { .. }
                        | ExprKind::None(_)
                        | ExprKind::Some(_)
                        | ExprKind::Unit
                        | ExprKind::Str(_)
                        | ExprKind::Index { .. }
                        | ExprKind::Call { .. },
                    ) => {
                        let id = *self
                            .indexes
                            .inputs
                            .law()
                            .program()
                            .expressions
                            .get(&span)
                            .ok_or(internal!("数値構成の元式がない"))?;
                        let mut values = Vec::new();
                        let mut arguments = Vec::new();
                        let mut known = true;
                        for child in &child_values {
                            self.tick()?;
                            if let Some(child) = child {
                                arguments.push(*child);
                                values.push(graph.scalar(*child)?.clone());
                            } else {
                                known = false;
                            }
                            self.tick()?;
                        }
                        match (known, *value) {
                            (true, Some(result)) if self.is_path(id)? => {
                                let actual = self
                                    .path_scalar_analysis(graph, graph.get(result)?, result.0)?
                                    .ok_or(internal!("Path値の元入力検査がない"))?;
                                if actual.known_value.as_ref() != Some(graph.scalar(result)?) {
                                    return Err(internal!("Pathの実子・値が元入力と違う").into());
                                }
                            }
                            (true, Some(result)) => {
                                if Some(graph.scalar(result)?)
                                    != self.composite_value(id, &values)?.as_ref()
                                    || graph.get(result)?.arguments != arguments
                                {
                                    return Err(internal!("数値構成の元子・結果値が違う").into());
                                }
                            }
                            (true, None) if self.composite_value(id, &values)?.is_none() => {}
                            (false, Some(result)) => {
                                let mut edges = vec![*expression];
                                edges.extend(children.iter().copied());
                                self.affine_source_analysis(graph, graph.get(result)?, result.0)?;
                                if analysis.known_value.as_ref() != Some(graph.scalar(result)?)
                                    || graph.get(result)?.arguments != edges
                                {
                                    return Err(
                                        internal!("Term相殺値の元Source・実引数が違う").into()
                                    );
                                }
                            }
                            (false, None) => {}
                            _ => return Err(internal!("未確定の数値構成から値を作っている").into()),
                        }
                    }
                    Some(ExprKind::Group(_)) => {
                        if *value != child_values[0] {
                            return Err(internal!("括弧の評価値不一致").into());
                        }
                    }
                    Some(ExprKind::Unary { op, .. }) => match (child_values[0], *value) {
                        (Some(operand), Some(result)) => {
                            let argument = if *op == UnOp::Not {
                                children[0]
                            } else {
                                operand
                            };
                            if graph.scalar(result)?
                                != &unary(*op, graph.scalar(operand)?, &self.control)?
                                || graph.get(result)?.arguments != [argument]
                            {
                                return Err(internal!("単項演算の元 operand・結果値が違う").into());
                            }
                        }
                        (None, Some(result)) if *op == UnOp::Neg => {
                            self.affine_source_analysis(graph, graph.get(result)?, result.0)?;
                            if graph.scalar(result)?
                                != analysis
                                    .known_value
                                    .as_ref()
                                    .ok_or(internal!("負号の定数値がない"))?
                                || graph.get(result)?.arguments != [*expression, children[0]]
                            {
                                return Err(internal!(
                                    "負号のアフィン定数値・元Source・実子が違う"
                                )
                                .into());
                            }
                        }
                        (None, None) if analysis.known_value.is_none() => {}
                        _ => return Err(internal!("単項演算の子値と結果値の有無が違う").into()),
                    },
                    Some(ExprKind::Dotted(_))
                        if data::expression(
                            self.indexes.inputs.law(),
                            *self
                                .indexes
                                .inputs
                                .law()
                                .program()
                                .expressions
                                .get(&span)
                                .ok_or(internal!("constructor元式がない"))?,
                            &self.control,
                        )?
                        .is_some() =>
                    {
                        let id = *self
                            .indexes
                            .inputs
                            .law()
                            .program()
                            .expressions
                            .get(&span)
                            .ok_or(internal!("constructor元式がない"))?;
                        if value.map(|r| graph.scalar(r)).transpose()?
                            != self.composite_value(id, &[])?.as_ref()
                        {
                            return Err(internal!("零引数constructor値が違う").into());
                        }
                    }
                    Some(ExprKind::Dotted(parts)) => {
                        if parts.len() == 1 {
                            self.check_name(
                                graph,
                                span,
                                bindings,
                                &parts[0].name,
                                *value,
                                &child_values,
                            )?;
                        } else {
                            self.check_field(
                                graph,
                                *expression,
                                child_values[0],
                                &parts[parts.len() - 1].name,
                                *value,
                            )?;
                        }
                    }
                    Some(ExprKind::Field { name, .. }) => {
                        self.check_field(graph, *expression, child_values[0], &name.name, *value)?
                    }
                    None => {
                        if let Some((id, count)) = self.dotted_prefix(span)?
                            && count > 1
                        {
                            let ExprKind::Dotted(parts) =
                                &self.indexes.inputs.law().exprs()[id].kind
                            else {
                                unreachable!()
                            };
                            self.check_field(
                                graph,
                                *expression,
                                child_values[0],
                                &parts[count - 1].name,
                                *value,
                            )?;
                        } else {
                            let source = std::str::from_utf8(
                                &self.indexes.inputs.sources().law().bytes()[span.0..span.1],
                            )
                            .map_err(|_| internal!("parameter token"))?;
                            self.check_name(graph, span, bindings, source, *value, &child_values)?;
                        }
                    }
                    _ => {}
                }
            }
        }
        self.tick()?;
        Ok(())
    }
    fn validate_native_evidence(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(), ValidationFailure> {
        match &node.payload {
            Some(Payload::TermComparison { .. } | Payload::TermCounterexample { .. }) => {
                self.validate_term_comparison_evidence(graph, node, limit)?;
            }
            Some(Payload::Normalization { .. }) => {
                self.affine_normalization_analysis(graph, node, limit)?;
            }
            Some(Payload::Domain { .. }) => self.validate_domain(graph, node, limit)?,
            Some(Payload::FiniteExhaustion { .. }) => {
                self.validate_finite_exhaustion(graph, node, limit)?
            }
            Some(Payload::Counterexample { .. })
                if node.arguments.first().is_some_and(|r| {
                    matches!(graph.get(*r).map(|n| &n.ty), Ok(NodeType::Expression(_)))
                }) =>
            {
                self.validate_quant_counter(graph, node, limit)?;
                return Ok(());
            }
            Some(Payload::EvaluationEvidence {
                instance,
                lhs,
                rhs,
                residual,
            }) => {
                let (evaluation, left, right) = self.evidence_operands(graph, node, *instance)?;
                if *lhs != left || *rhs != right {
                    return Err(internal!("評価証拠が元の左右値を指していない").into());
                }
                let Some(Payload::Evaluation { parts, .. }) = &graph.get(evaluation)?.payload
                else {
                    unreachable!()
                };
                let expression = self.evaluation(graph, evaluation)?.0;
                let body = self.instance_evaluation(graph, *instance, evaluation)?;
                let body_expression = self.evaluation(graph, body)?.0;
                let span = self.expression_span(graph, body_expression)?;
                let comparison=self.indexes.inputs.law().program().expressions.get(&span).is_some_and(|id|
                    matches!(self.indexes.inputs.law().exprs()[*id].kind,ExprKind::Binary {op,..} if is_comparison(op)));
                let expected = if !comparison
                    || matches!(
                        &graph.get(expression)?.payload,
                        Some(Payload::Transform { .. })
                    ) {
                    None
                } else {
                    parts
                        .last()
                        .ok_or(internal!("証拠の評価 part がない"))?
                        .residual
                };
                if *residual != expected {
                    return Err(internal!("証拠の残差が元評価と違う").into());
                }
            }
            Some(Payload::Counterexample {
                bindings,
                left,
                right,
                facts,
            }) => {
                let instance = *node
                    .arguments
                    .first()
                    .ok_or(internal!("反例に LawInstance がない"))?;
                let (evaluation, l, r) = self.evidence_operands(graph, node, instance)?;
                if *left != l || *right != r {
                    return Err(internal!("反例が元式の左右値を指していない").into());
                }
                let (_, bs, v) = self.evaluation(graph, evaluation)?;
                if bs != bindings
                    || v.map(|r| graph.scalar(r)).transpose()? != Some(&Scalar::Bool(false))
                {
                    return Err(internal!("反例の元束縛・false 評価不一致").into());
                }
                if !graph
                    .get(evaluation)?
                    .support
                    .matches_flat(facts, &self.control)?
                {
                    return Err(internal!("反例 facts が元評価と違う").into());
                }
                for fact in facts {
                    self.tick()?;
                    self.fact(fact)?;
                    self.tick()?;
                }
            }
            Some(Payload::Proposition { instance }) => {
                graph.validate_proposition_evidence(node)?;
                for &reference in &node.evidence {
                    self.tick()?;
                    self.validate_at(graph, graph.get(reference)?, reference.0)?;
                    self.tick()?;
                }
                let evaluation = *node
                    .arguments
                    .get(1)
                    .ok_or(internal!("命題に元評価がない"))?;
                self.instance_evaluation(graph, *instance, evaluation)?;
                let (_, _, v) = self.evaluation(graph, evaluation)?;
                let status = match v.map(|r| graph.scalar(r)).transpose()? {
                    Some(Scalar::Bool(true)) => Decision::Established,
                    Some(Scalar::Bool(false)) => Decision::Refuted,
                    None => Decision::Undetermined,
                    _ => return Err(internal!("命題 body の型").into()),
                };
                if node.judgment.as_ref().map(|j| j.status) != Some(status) {
                    return Err(internal!("命題判断が元 body と違う").into());
                }
            }
            _ => {}
        }
        if matches!(
            node.payload,
            Some(
                Payload::EvaluationEvidence { .. }
                    | Payload::Counterexample { .. }
                    | Payload::Proposition { .. }
            )
        ) {
            let evaluation = *node
                .arguments
                .get(1)
                .ok_or(internal!("結論に適用評価がない"))?;
            if !node
                .support
                .same_facts(&graph.get(evaluation)?.support, &self.control)?
                || node.scope != graph.get(evaluation)?.scope
            {
                return Err(internal!("結論の支持・範囲が適用評価と合わない").into());
            }
        }
        self.tick()?;
        Ok(())
    }
    // let/if の Scalar は未知の子を値へ補完せず、元順の子 Evaluation を引数にする。
    // Scalar の挿入位置で own Source と各子を再検査し、親がまだなくても帰属を確かめる。
    fn lexical_source_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<SourceAnalysis, ValidationFailure> {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            self.tick()?;
            let Rule::Input {
                kind: "law",
                location: Location::Law { span },
            } = &node.rule
            else {
                return Err(internal!("let/if 値に元出現がない").into());
            };
            let id = self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(span)
                .copied();
            if let Some(domain) = node.arguments.first().copied()
                && graph.get(domain)?.ty == NodeType::Domain
                && let Some(name) = self.find_name_token(*span)?
            {
                let source = *graph
                    .get(domain)?
                    .arguments
                    .first()
                    .ok_or(internal!("型binder Domainの元Sourceがない"))?;
                let bindings = self.expression_bindings(graph, source)?;
                if let Some((actual, expected)) =
                    self.type_iteration_argument(graph, *span, name, bindings)?
                {
                    let analysis = self.analyze_source(graph, *span, bindings)?;
                    if actual != domain
                        || node.arguments != [domain]
                        || !matches!(node.scalar_payload(),Some(value) if value==&expected)
                        || node.ty != NodeType::Value(expected.ty())
                        || node.scope != analysis.scope
                        || !node.support.same_facts(&analysis.support, &self.control)?
                        || !node.evidence.is_empty()
                        || !node.reasons.is_empty()
                    {
                        return Err(internal!("型binderの元型/要素/Domain/Scope/支持が違う").into());
                    }
                    return Ok(analysis);
                }
            }
            let binder = if let Some(name) = self.find_name_token(*span)? {
                {
                    let bindings = node
                        .arguments
                        .first()
                        .and_then(|reference| match &graph.get(*reference).ok()?.payload {
                            Some(Payload::Evaluation { bindings, .. }) => Some(bindings.as_slice()),
                            _ => None,
                        })
                        .unwrap_or(&[]);
                    if let Some(input) = self.iteration_argument(graph, *span, name, bindings)? {
                        Some(input)
                    } else {
                        self.pattern_argument(graph, *span, name, bindings)?
                    }
                }
            } else {
                None
            };
            let operands = if let Some((domain, _)) = &binder {
                let source = self.evaluation(graph, *domain)?.0;
                vec![
                    *self
                        .indexes
                        .inputs
                        .law()
                        .program()
                        .expressions
                        .get(&self.expression_span(graph, source)?)
                        .ok_or(internal!("反復domain元式がない"))?,
                ]
            } else if let Some(id) = id {
                match self.indexes.inputs.law().exprs()[id].kind {
                    ExprKind::Let { value, body, .. } => vec![value, body],
                    ExprKind::Match {
                        scrutinee,
                        ref arms,
                    } => {
                        let input = *node
                            .arguments
                            .first()
                            .ok_or(internal!("match生成値にscrutinee辺がない"))?;
                        let value = self
                            .evaluation(graph, input)?
                            .2
                            .map(|v| graph.scalar(v))
                            .transpose()?;
                        let bindings = self.evaluation(graph, input)?.1;
                        let arm = self
                            .select_match_arm(
                                graph,
                                id,
                                bindings,
                                value,
                                self.evaluation(graph, input)?.0,
                            )?
                            .ok_or(internal!("未知matchに生成値がある"))?;
                        vec![scrutinee, arms[arm].body]
                    }
                    ExprKind::Dotted(ref parts) if parts.len() == 1 => {
                        let (matching, _, _) = self
                            .pattern_binding(*span, &parts[0].name)?
                            .ok_or(internal!("生成値の元patternがない"))?;
                        let ExprKind::Match { scrutinee, .. } =
                            self.indexes.inputs.law().exprs()[matching].kind
                        else {
                            unreachable!()
                        };
                        vec![scrutinee]
                    }
                    ExprKind::If {
                        cond,
                        then_branch,
                        else_branch,
                    } => vec![cond, then_branch, else_branch],
                    _ => return Err(internal!("let/if 値の元式形が違う").into()),
                }
            } else {
                let (matching, _, _) = self
                    .pattern_binding(*span, self.name_token(*span)?)?
                    .ok_or(internal!("fragmentの元patternがない"))?;
                let ExprKind::Match { scrutinee, .. } =
                    self.indexes.inputs.law().exprs()[matching].kind
                else {
                    unreachable!()
                };
                vec![scrutinee]
            };
            let Some(scalar) = node.scalar_payload() else {
                return Err(internal!("let/if 結果が通常値でない").into());
            };
            if node.ty != NodeType::Value(scalar.ty())
                || id
                    .is_some_and(|id| self.indexes.inputs.law().expr_type(id) != Some(&scalar.ty()))
                || node.arguments.len() != operands.len()
            {
                return Err(internal!("let/if 値の元型・引数数が違う").into());
            }
            let mut bindings = None;
            for (&reference, operand) in node.arguments.iter().zip(operands) {
                self.tick()?;
                if reference.0 >= limit {
                    return Err(internal!("let/if の子評価が既出でない").into());
                }
                graph.expect(
                    reference,
                    &NodeType::Evaluation(
                        self.indexes
                            .inputs
                            .law()
                            .expr_type(operand)
                            .ok_or(internal!("let/if 元子の型がない"))?
                            .clone(),
                    ),
                )?;
                if binder
                    .as_ref()
                    .is_some_and(|(domain, _)| *domain != reference)
                    || (binder.is_none()
                        && graph.context_at(reference.0) != self.current_context(graph))
                {
                    return Err(internal!("let/if子が別frameに属する").into());
                }
                self.recheck_evaluation(graph, reference)?;
                let (expression, actual, _) = self.evaluation(graph, reference)?;
                self.source_matches(graph, expression, operand)?;
                if bindings.is_some_and(|previous| previous != actual) {
                    return Err(internal!("let/if の子束縛が違う").into());
                }
                bindings = Some(actual);
                self.tick()?;
            }
            let bindings = bindings.ok_or(internal!("let/if の子束縛がない"))?;
            let mut source_found = false;
            for index in self.context_candidates(graph, limit)? {
                self.tick()?;
                let source = graph.get(NodeRef(index))?;
                if graph.context_at(index) == self.current_context(graph)
                    && source.ty == NodeType::Expression(scalar.ty())
                    && matches!(&source.payload, Some(Payload::Expression {location: Location::Law {span: actual}, bindings: b, parameters}) if actual == span && b == bindings && parameters.is_empty())
                {
                    let candidate = (|| -> Result<(), ValidationFailure> {
                        if !matches!(&source.rule, Rule::Input {kind: "law", location: Location::Law {span: actual}} if actual == span)
                        {
                            return Err(internal!("let/if Source の元規則が違う").into());
                        }
                        let mut arguments = Vec::new();
                        for binding in bindings {
                            self.tick()?;
                            if binding.value.0 >= index {
                                return Err(internal!("let/if Source の束縛が既出でない").into());
                            }
                            arguments.push(binding.value);
                            self.tick()?;
                        }
                        if self.source_arguments(graph, *span, bindings)? != source.arguments {
                            return Err(internal!("let/if Source の引数と束縛が違う").into());
                        }
                        self.validate_at(graph, source, index)
                    })();
                    match candidate {
                        Ok(()) => source_found = true,
                        Err(ValidationFailure::Stop(reason)) => {
                            return Err(ValidationFailure::Stop(reason));
                        }
                        Err(ValidationFailure::Internal(_)) => {}
                        Err(failure @ ValidationFailure::UnsupportedExpression { .. }) => {
                            return Err(failure);
                        }
                    }
                }
                self.tick()?;
            }
            if !source_found {
                return Err(internal!("let/if 値に既出の own Source がない").into());
            }
            let analysis = self.resolve_analysis(
                graph,
                self.analyze_source(graph, *span, bindings)?,
                &node.arguments,
            )?;
            if analysis.known_value.as_ref() != Some(scalar)
                || !node.support.same_facts(&analysis.support, &self.control)?
                || analysis.scalar_scope.as_ref() != Some(&node.scope)
            {
                return Err(internal!("let/if 値・支持・Scope が元式・実入力と違う").into());
            }
            self.tick()?;
            Ok(analysis)
        })
    }
    /// law の値は親 Evaluation より先に挿入する。既存の Scalar 引数を保ったまま、
    /// cutoff 未満の own Source と元子 Evaluation を構成の証人として照合する。
    fn scalar_source_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<SourceAnalysis, ValidationFailure> {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            self.tick()?;
            if let Some(analysis) = self.path_scalar_analysis(graph, node, limit)? {
                return Ok(analysis);
            }
            let Rule::Input {
                kind: "law",
                location: Location::Law { span },
            } = &node.rule
            else {
                return Err(internal!("生成値に元 Law 出現がない").into());
            };
            let Some(scalar) = node.scalar_payload() else {
                return Err(internal!("元 Law の生成値が通常 Scalar でない").into());
            };
            if node.arguments.first().is_some_and(|reference| {
                matches!(
                    graph.get(*reference).map(|node| &node.payload),
                    Ok(Some(Payload::Expression { .. }))
                )
            }) {
                if scalar.ty() == Type::Bool
                    && !matches!(
                        self.indexes.inputs.law().exprs()[*self
                            .indexes
                            .inputs
                            .law()
                            .program()
                            .expressions
                            .get(span)
                            .ok_or(internal!("生成Boolの元式がない"))?]
                        .kind,
                        ExprKind::Call { .. } | ExprKind::Index { .. }
                    )
                {
                    return self.affine_comparison_source_analysis(graph, node, limit);
                }
                return self.affine_source_analysis(graph, node, limit);
            }
            let id = *self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(span)
                .ok_or(internal!("生成値の元 AST がない"))?;
            let law = self.indexes.inputs.law();
            let operands = match law.exprs()[id].kind {
                ExprKind::Int(_) | ExprKind::Bool(_) => vec![],
                ExprKind::Dotted(_) if data::expression(law, id, &self.control)?.is_some() => {
                    vec![]
                }
                ExprKind::Unary {
                    op: UnOp::Neg,
                    operand,
                } => vec![operand],
                ExprKind::Binary { op, lhs, rhs } if !is_boolean_binary(op) => vec![lhs, rhs],
                ExprKind::Fn { .. }
                | ExprKind::Tuple(_)
                | ExprKind::ListLit { .. }
                | ExprKind::SetLit { .. }
                | ExprKind::None(_)
                | ExprKind::Some(_)
                | ExprKind::Unit
                | ExprKind::Str(_)
                | ExprKind::Index { .. }
                | ExprKind::Call { .. } => self
                    .composite_children(id)?
                    .ok_or(internal!("元数値構成の子がない"))?,
                _ => return Err(internal!("Scalar 引数から構成できる元式でない").into()),
            };
            let ty = scalar.ty();
            if law.expr_type(id) != Some(&ty)
                || node.ty != NodeType::Value(ty.clone())
                || node.arguments.len() != operands.len()
            {
                return Err(internal!("生成 Scalar の型・引数数が元 AST と違う").into());
            }
            for (&argument, &operand) in node.arguments.iter().zip(&operands) {
                self.tick()?;
                if argument.0 >= limit {
                    return Err(internal!("生成値の引数 Scalar が既出でない").into());
                }
                graph.expect(
                    argument,
                    &NodeType::Value(
                        law.expr_type(operand)
                            .ok_or(internal!("元子の型がない"))?
                            .clone(),
                    ),
                )?;
                graph.scalar(argument)?;
                self.tick()?;
            }
            for source_index in self.context_candidates(graph, limit)? {
                let source = &graph.nodes[source_index];
                self.tick()?;
                let Some(Payload::Expression {
                    location: Location::Law { span: actual },
                    bindings,
                    parameters,
                }) = &source.payload
                else {
                    self.tick()?;
                    continue;
                };
                if actual != span || graph.context_at(source_index) != self.current_context(graph) {
                    self.tick()?;
                    continue;
                }
                let candidate = (|| -> Result<SourceAnalysis, ValidationFailure> {
                    if source.ty != NodeType::Expression(ty.clone())
                        || !parameters.is_empty()
                        || !matches!(&source.rule, Rule::Input { kind: "law", location: Location::Law { span: actual } } if actual == span)
                    {
                        return Err(internal!("生成値の own Source の型・出所が違う").into());
                    }
                    let mut arguments = Vec::new();
                    for binding in bindings {
                        self.tick()?;
                        if binding.value.0 >= source_index {
                            return Err(internal!("own Source の束縛が既出でない").into());
                        }
                        arguments.push(binding.value);
                        self.tick()?;
                    }
                    if source.arguments != self.source_arguments(graph, *span, bindings)? {
                        return Err(internal!("own Source の引数と束縛が違う").into());
                    }
                    self.validate_at(graph, source, source_index)?;
                    let analysis = self.resolve_analysis(
                        graph,
                        self.analyze_source(graph, *span, bindings)?,
                        &node.arguments,
                    )?;
                    if analysis.known_value.as_ref() != Some(scalar)
                        || !node.support.same_facts(&analysis.support, &self.control)?
                        || analysis.scalar_scope.as_ref() != Some(&node.scope)
                    {
                        return Err(internal!(
                            "生成値・支持・ScalarScope が own Source の実入力と違う"
                        )
                        .into());
                    }
                    for (&argument, &operand) in node.arguments.iter().zip(&operands) {
                        self.tick()?;
                        if !self
                            .has_operand_evaluation(graph, limit, operand, bindings, argument)?
                        {
                            return Err(internal!("生成値の引数に元子 Evaluation がない").into());
                        }
                        self.tick()?;
                    }
                    Ok(analysis)
                })();
                match candidate {
                    Ok(analysis) => {
                        self.tick()?;
                        return Ok(analysis);
                    }
                    Err(ValidationFailure::Stop(reason)) => {
                        return Err(ValidationFailure::Stop(reason));
                    }
                    Err(ValidationFailure::Internal(_)) => {}
                    Err(failure @ ValidationFailure::UnsupportedExpression { .. }) => {
                        return Err(failure);
                    }
                }
                self.tick()?;
            }
            self.tick()?;
            Err(internal!("生成 Scalar に既出の own Source・元子評価の証人がない").into())
        })
    }
    fn tuple_affine_comparison(
        &self,
        op: BinOp,
        left: &super::term::affine::Value,
        right: &super::term::affine::Value,
        ty: &Type,
        span: (usize, usize),
    ) -> Result<Option<(Scalar, Scalar)>, ValidationFailure> {
        let difference = super::term::affine::operation(
            BinOp::Sub,
            left,
            right,
            ty,
            self.indexes.inputs.law(),
            span,
            &self.control,
        )?;
        let Some(residual) = difference.known(&self.control)? else {
            return Ok(None);
        };
        let value = numeric::binary(
            op,
            &residual,
            &numeric::zero(ty, &self.control)?,
            &self.control,
        )?;
        Ok(Some((value, residual)))
    }
    /// 通常値を持たない元左右から、定数残差による Eq/Ne だけを返す。
    pub(super) fn affine_comparison(
        &self,
        graph: &Graph,
        span: (usize, usize),
        bindings: &[Binding],
    ) -> Result<Option<(Scalar, Scalar)>, ValidationFailure> {
        self.validation_graph_session(graph, || {
            self.tick()?;
            let id = *self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(&span)
                .ok_or(internal!("比較の元ASTがない"))?;
            let ExprKind::Binary {
                op: op @ (BinOp::Eq | BinOp::Ne),
                lhs,
                rhs,
            } = self.indexes.inputs.law().exprs()[id].kind
            else {
                return Ok(None);
            };
            let left =
                self.analyze_source(graph, self.indexes.inputs.law().exprs()[lhs].span, bindings)?;
            let right =
                self.analyze_source(graph, self.indexes.inputs.law().exprs()[rhs].span, bindings)?;
            if left.known_value.is_some() && right.known_value.is_some() {
                return Ok(None);
            }
            let ty = self
                .indexes
                .inputs
                .law()
                .expr_type(lhs)
                .ok_or(internal!("比較の元左型がない"))?;
            if matches!(ty, Type::Tuple(_)) && numeric::is_numeric_type(ty, &self.control)? {
                let symbolic = |v: &SourceAnalysis| {
                    v.known_value
                        .as_ref()
                        .map(|v| super::term::affine::Value::Known(v.clone()))
                        .or_else(|| {
                            v.affine
                                .as_ref()
                                .map(|v| super::term::affine::Value::Number((**v).clone()))
                        })
                        .or_else(|| v.symbolic.as_deref().cloned())
                        .unwrap_or_else(|| super::term::affine::Value::Unsupported(ty.clone()))
                };
                return self.tuple_affine_comparison(
                    op,
                    &symbolic(&left),
                    &symbolic(&right),
                    ty,
                    span,
                );
            }
            super::affine::equality(
                op,
                left.affine.as_deref(),
                right.affine.as_deref(),
                &self.control,
            )
        })
    }
    /// 差の導出に先行する own Source と元実子を、親 Evaluation に頼らず確定する。
    fn affine_comparison_parts(
        &self,
        graph: &Graph,
        own: NodeRef,
        left: NodeRef,
        right: NodeRef,
        limit: usize,
    ) -> Result<AffineComparison, ValidationFailure> {
        self.tick()?;
        if !(own.0 < left.0 && left.0 < right.0 && right.0 < limit) {
            return Err(internal!("アフィン比較の元Source・実左右の既出順が違う").into());
        }
        let context = self.current_context(graph);
        let source = graph.get(own)?;
        let Some(Payload::Expression {
            location: Location::Law { span },
            bindings,
            parameters,
        }) = &source.payload
        else {
            return Err(internal!("アフィン比較の元Sourceが原式でない").into());
        };
        let law = self.indexes.inputs.law();
        let id = *self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(span)
            .ok_or(internal!("アフィン比較の元ASTがない"))?;
        let ExprKind::Binary {
            op: op @ (BinOp::Eq | BinOp::Ne),
            lhs,
            rhs,
        } = law.exprs()[id].kind
        else {
            return Err(internal!("アフィン比較の元SourceがEq/Neでない").into());
        };
        let ty = law
            .expr_type(lhs)
            .ok_or(internal!("アフィン比較の元左型がない"))?;
        if !numeric::is_numeric_type(ty, &self.control)?
            || law.expr_type(rhs) != Some(ty)
            || law.expr_type(id) != Some(&Type::Bool)
            || source.ty != NodeType::Expression(Type::Bool)
            || !parameters.is_empty()
            || !matches!(&source.rule, Rule::Input {kind:"law",location:Location::Law{span:actual}} if actual==span)
            || source.arguments != self.source_arguments(graph, *span, bindings)?
            || graph.context_at(own.0) != context
        {
            return Err(internal!("アフィン比較の元型・束縛・出所が違う").into());
        }
        self.validate_at(graph, source, own.0)?;
        let mut operands = [own; 2];
        let mut known = true;
        for (index, (reference, operand)) in [(left, lhs), (right, rhs)].into_iter().enumerate() {
            self.tick()?;
            graph.expect(reference, &NodeType::Evaluation(ty.clone()))?;
            if graph.context_at(reference.0) != context {
                return Err(internal!("アフィン比較の実左右が別Contextに属する").into());
            }
            self.recheck_evaluation(graph, reference)?;
            let (expression, actual, value) = self.evaluation(graph, reference)?;
            self.source_matches(graph, expression, operand)?;
            if expression.0 >= reference.0
                || graph.context_at(expression.0) != context
                || actual != bindings
            {
                return Err(internal!("アフィン比較の実左右Source・束縛が違う").into());
            }
            operands[index] = expression;
            known &= value.is_some();
            self.tick()?;
        }
        if known {
            return Err(internal!("通常の既知左右をアフィン比較の証拠へ付け替えている").into());
        }
        let (value, residual) = self
            .affine_comparison(graph, *span, bindings)?
            .ok_or(internal!("アフィン比較の差が元入力から定数にならない"))?;
        let analysis = self.resolve_analysis(
            graph,
            self.analyze_source(graph, *span, bindings)?,
            &[left, right],
        )?;
        if analysis.known_value.as_ref() != Some(&value)
            || analysis.scalar_scope.as_ref() != Some(&analysis.scope)
            || residual.ty() != *ty
        {
            return Err(internal!("アフィン比較の元式分析と定数残差が違う").into());
        }
        if numeric::binary(
            op,
            &residual,
            &numeric::zero(ty, &self.control)?,
            &self.control,
        )? != value
        {
            return Err(internal!("アフィン比較のEq/Ne判断が残差零性と違う").into());
        }
        self.tick()?;
        Ok(AffineComparison {
            analysis,
            value,
            residual,
            operands,
        })
    }
    fn affine_difference_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<AffineComparison, ValidationFailure> {
        let Some(Payload::Transform {
            operation: TransformOp::Difference,
            operands,
            bindings,
        }) = &node.payload
        else {
            return Err(internal!("アフィン比較の差Expressionでない").into());
        };
        let [own, left, right] = node.arguments.as_slice() else {
            return Err(internal!("アフィン比較の差Expressionの元実辺が違う").into());
        };
        let parts = self.affine_comparison_parts(graph, *own, *left, *right, limit)?;
        if operands.as_slice() != parts.operands
            || bindings != self.expression_bindings(graph, *own)?
            || node.ty != NodeType::Expression(parts.residual.ty())
            || !matches!(&node.rule, Rule::Construction("expression"))
            || node.scope != parts.analysis.scope
            || !node
                .support
                .same_facts(&parts.analysis.support, &self.control)?
            || !node.evidence.is_empty()
            || !node.reasons.is_empty()
            || node.judgment.is_some()
        {
            return Err(internal!("差Expressionの元左右・型・Scope・構成が違う").into());
        }
        Ok(parts)
    }
    fn affine_residual_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<AffineComparison, ValidationFailure> {
        let [difference, own, left, right] = node.arguments.as_slice() else {
            return Err(internal!("アフィン比較の残差の元実辺が違う").into());
        };
        if difference.0 >= limit {
            return Err(internal!("アフィン比較の差Expressionが既出でない").into());
        }
        let source = graph.get(*difference)?;
        if source.arguments != [*own, *left, *right]
            || graph.context_at(difference.0) != self.current_context(graph)
        {
            return Err(internal!("アフィン比較の残差が別の元比較を指す").into());
        }
        self.validate_at(graph, source, difference.0)?;
        let parts = self.affine_difference_analysis(graph, source, difference.0)?;
        if node.ty != NodeType::Value(parts.residual.ty())
            || !matches!(node.scalar_payload(), Some(value) if value==&parts.residual)
            || !matches!(&node.rule, Rule::Construction("evaluation"))
            || node.scope != parts.analysis.scope
            || !node
                .support
                .same_facts(&parts.analysis.support, &self.control)?
            || !node.evidence.is_empty()
            || !node.reasons.is_empty()
            || node.judgment.is_some()
        {
            return Err(internal!("アフィン比較の残差値・型・支持・Scopeが元入力と違う").into());
        }
        Ok(parts)
    }
    fn affine_normalization_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<AffineComparison, ValidationFailure> {
        let Some(Payload::Normalization {
            before,
            after,
            steps,
        }) = &node.payload
        else {
            return Err(internal!("アフィン比較のnormalization証拠でない").into());
        };
        let [own, left, right, difference, residual] = node.arguments.as_slice() else {
            return Err(internal!("normalizationの元実辺が違う").into());
        };
        if before != difference
            || after != residual
            || !(difference.0 < residual.0 && residual.0 < limit)
        {
            return Err(internal!("normalizationの差・残差・既出順が違う").into());
        }
        let value = graph.get(*residual)?;
        if value.arguments != [*difference, *own, *left, *right]
            || graph.context_at(residual.0) != self.current_context(graph)
        {
            return Err(internal!("normalizationの残差が別の元比較を指す").into());
        }
        self.validate_at(graph, value, residual.0)?;
        let parts = self.affine_residual_analysis(graph, value, residual.0)?;
        if steps.as_slice() != [parts.operands[0], parts.operands[1], *difference]
            || node.ty != NodeType::Evidence
            || !matches!(&node.rule, Rule::Construction("evidence"))
            || node.scope != parts.analysis.scope
            || !node
                .support
                .same_facts(&parts.analysis.support, &self.control)?
            || !node.evidence.is_empty()
            || !node.reasons.is_empty()
            || node.judgment.is_some()
        {
            return Err(internal!("normalizationのsteps・支持・Scope・構成が元入力と違う").into());
        }
        Ok(parts)
    }
    fn affine_comparison_source_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<SourceAnalysis, ValidationFailure> {
        let [own, left, right, difference, residual, normalization] = node.arguments.as_slice()
        else {
            return Err(internal!("アフィン比較Boolの元実辺が違う").into());
        };
        if normalization.0 >= limit {
            return Err(internal!("アフィン比較Boolのnormalizationが既出でない").into());
        }
        let evidence = graph.get(*normalization)?;
        if evidence.arguments != [*own, *left, *right, *difference, *residual]
            || graph.context_at(normalization.0) != self.current_context(graph)
        {
            return Err(internal!("アフィン比較Boolが別のnormalizationを指す").into());
        }
        self.validate_at(graph, evidence, normalization.0)?;
        let parts = self.affine_normalization_analysis(graph, evidence, normalization.0)?;
        let span = self.expression_span(graph, *own)?;
        if node.ty != NodeType::Value(Type::Bool)
            || !matches!(node.scalar_payload(), Some(value) if value==&parts.value)
            || !matches!(&node.rule, Rule::Input {kind:"law",location:Location::Law{span:actual}} if *actual==span)
            || node.evidence != [*normalization]
            || node.scope != parts.analysis.scope
            || !node
                .support
                .same_facts(&parts.analysis.support, &self.control)?
            || !node.reasons.is_empty()
            || node.judgment.is_some()
        {
            return Err(
                internal!("アフィン比較Boolの値・型・元演算・支持・Scope・証拠が違う").into(),
            );
        }
        Ok(parts.analysis)
    }
    /// 相殺で確定した Z/Q Scalar は own Source と実子 Evaluation を直接保持する。
    /// 正規形の申告や後から挿入される親 Evaluation に頼らず、元入力から再分析する。
    fn affine_source_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<SourceAnalysis, ValidationFailure> {
        self.tick()?;
        let Rule::Input {
            kind: "law",
            location: Location::Law { span },
        } = &node.rule
        else {
            return Err(internal!("アフィン定数値の元 Law 出現がない").into());
        };
        let Some(scalar) = node.scalar_payload() else {
            return Err(internal!("アフィン定数値が通常 Scalar でない").into());
        };
        let ty = scalar.ty();
        let law = self.indexes.inputs.law();
        let id = *self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(span)
            .ok_or(internal!("アフィン定数値の元 AST がない"))?;
        let operands = match law.exprs()[id].kind {
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => vec![operand],
            ExprKind::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                lhs,
                rhs,
            } => vec![lhs, rhs],
            ExprKind::Call { callee, ref args }
                if matches!(law.expr_type(callee), Some(Type::Term(..))) =>
            {
                std::iter::once(callee)
                    .chain(args.iter().copied())
                    .collect()
            }
            ExprKind::Index { base, .. } => vec![base],
            _ => {
                return Err(
                    internal!("相殺値が加減算・定数倍・負号・Term適用・射影以外を指す").into(),
                );
            }
        };
        // Term適用・射影はDataなども定数になり、元式の再計算で値を照合する。
        if law.expr_type(id) != Some(&ty)
            || node.ty != NodeType::Value(ty.clone())
            || node.arguments.len() != operands.len() + 1
        {
            return Err(internal!("アフィン定数値の型・構成入力数が違う").into());
        }
        let own = node.arguments[0];
        if own.0 >= limit || graph.context_at(own.0) != self.current_context(graph) {
            return Err(internal!("アフィン定数値の own Source が既出の同じ実評価でない").into());
        }
        let source = graph.get(own)?;
        let Some(Payload::Expression {
            location: Location::Law { span: actual },
            parameters,
            bindings,
        }) = &source.payload
        else {
            return Err(internal!("アフィン定数値の own Source が元式でない").into());
        };
        if actual != span
            || !parameters.is_empty()
            || source.ty != NodeType::Expression(ty.clone())
            || !matches!(&source.rule, Rule::Input { kind: "law", location: Location::Law { span: actual } } if actual == span)
            || source.arguments != self.source_arguments(graph, *span, bindings)?
        {
            return Err(internal!("アフィン定数値の own Source の出現・束縛・型が違う").into());
        }
        self.validate_at(graph, source, own.0)?;
        let children = &node.arguments[1..];
        let mut previous = own.0;
        let mut values = Vec::new();
        for (&reference, operand) in children.iter().zip(operands) {
            self.tick()?;
            if reference.0 <= previous
                || reference.0 >= limit
                || graph.context_at(reference.0) != self.current_context(graph)
            {
                return Err(
                    internal!("アフィン定数値の実子 Evaluation の出現順・実評価が違う").into(),
                );
            }
            let operand_type = law
                .expr_type(operand)
                .ok_or(internal!("相殺値の元子型がない"))?;
            graph.expect(reference, &NodeType::Evaluation(operand_type.clone()))?;
            self.recheck_evaluation(graph, reference)?;
            let (expression, actual_bindings, value) = self.evaluation(graph, reference)?;
            self.source_matches(graph, expression, operand)?;
            if actual_bindings != bindings
                || graph.context_at(expression.0) != self.current_context(graph)
                || expression.0 >= reference.0
            {
                return Err(internal!("アフィン定数値の実子 Source・元束縛が違う").into());
            }
            values.push(value.map(|reference| graph.scalar(reference)).transpose()?);
            previous = reference.0;
            self.tick()?;
        }
        let ordinary = match law.exprs()[id].kind {
            ExprKind::Unary { op, .. } => values[0]
                .map(|value| unary(op, value, &self.control))
                .transpose()?,
            ExprKind::Binary { op, .. } => partial_binary(
                op,
                values[0],
                values[1],
                self.indexes.inputs.law(),
                *span,
                &self.control,
            )?,
            ExprKind::Call { .. } | ExprKind::Index { .. } => {
                if values.iter().all(Option::is_some) {
                    self.composite_value(
                        id,
                        &values
                            .iter()
                            .map(|v| v.unwrap().clone())
                            .collect::<Vec<_>>(),
                    )?
                } else {
                    None
                }
            }
            _ => unreachable!(),
        };
        if ordinary.is_some() {
            return Err(internal!("通常算術で確定する値にアフィン専用構成を使っている").into());
        }
        let analysis = self.resolve_analysis(
            graph,
            self.analyze_source(graph, *span, bindings)?,
            children,
        )?;
        let recomputed = if matches!(
            law.exprs()[id].kind,
            ExprKind::Call { .. } | ExprKind::Index { .. }
        ) || matches!(ty, Type::Tuple(_)) && analysis.symbolic.is_some()
        {
            analysis.known_value.clone()
        } else {
            analysis
                .affine
                .as_ref()
                .map(|form| form.value(&self.control))
                .transpose()?
                .flatten()
        };
        if recomputed.as_ref() != Some(scalar)
            || analysis.known_value.as_ref() != Some(scalar)
            || !node.support.same_facts(&analysis.support, &self.control)?
            || analysis.scalar_scope.as_ref() != Some(&node.scope)
        {
            return Err(internal!("アフィン定数値・係数相殺・支持・Scope が元入力と違う").into());
        }
        self.tick()?;
        Ok(analysis)
    }
    /// 数値の差というだけでは残差でない。既出の実数値等号と同じ束縛・左右の
    /// child Evaluation を証人にし、親 Evaluation 未挿入の prefix でも帰属を閉じる。
    fn residual_source_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<SourceAnalysis, ValidationFailure> {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            self.tick()?;
            if node.arguments.first().is_some_and(|reference| {
                matches!(
                    &graph.get(*reference).map(|node| &node.payload),
                    Ok(Some(Payload::Transform {
                        operation: TransformOp::Difference,
                        ..
                    }))
                )
            }) {
                return Ok(self.affine_residual_analysis(graph, node, limit)?.analysis);
            }
            let Some(residual) = node.scalar_payload() else {
                return Err(internal!("残差が通常 Scalar でない").into());
            };
            let ty = residual.ty();
            if !numeric::is_numeric_type(&ty, &self.control)? {
                return Err(internal!("残差が数値型でない").into());
            }
            if node.ty != NodeType::Value(ty.clone())
                || !matches!(&node.rule, Rule::Construction("evaluation"))
                || node.arguments.len() != 2
            {
                return Err(internal!("残差の型・構成規則・引数数が違う").into());
            }
            for &argument in &node.arguments {
                self.tick()?;
                if argument.0 >= limit {
                    return Err(internal!("残差の引数 Scalar が既出でない").into());
                }
                graph.expect(argument, &NodeType::Value(ty.clone()))?;
                numeric::check(graph.scalar(argument)?, &self.control)?;
                self.tick()?;
            }
            let left = graph.scalar(node.arguments[0])?;
            let right = graph.scalar(node.arguments[1])?;
            if numeric::binary(BinOp::Sub, left, right, &self.control)? != *residual {
                return Err(internal!("残差が元左右の正確な差でない").into());
            }
            for source_index in self.context_candidates(graph, limit)? {
                let source = &graph.nodes[source_index];
                self.tick()?;
                if graph.context_at(source_index) != self.current_context(graph) {
                    continue;
                }
                let Some(Payload::Expression {
                    location: Location::Law { span },
                    bindings,
                    parameters,
                }) = &source.payload
                else {
                    self.tick()?;
                    continue;
                };
                let Some(&id) = self.indexes.inputs.law().program().expressions.get(span) else {
                    self.tick()?;
                    continue;
                };
                let law = self.indexes.inputs.law();
                let ExprKind::Binary {
                    op: BinOp::Eq,
                    lhs,
                    rhs,
                } = law.exprs()[id].kind
                else {
                    self.tick()?;
                    continue;
                };
                let candidate = (|| -> Result<SourceAnalysis, ValidationFailure> {
                    if law.expr_type(id) != Some(&Type::Bool)
                        || law.expr_type(lhs) != Some(&ty)
                        || law.expr_type(rhs) != Some(&ty)
                        || source.ty != NodeType::Expression(Type::Bool)
                        || !parameters.is_empty()
                        || !matches!(&source.rule, Rule::Input { kind: "law", location: Location::Law { span: actual } } if actual == span)
                    {
                        return Err(internal!("残差の 数値等号 Source の型・出所が違う").into());
                    }
                    for binding in bindings {
                        self.tick()?;
                        if binding.value.0 >= source_index {
                            return Err(internal!("数値等号 Source の束縛が既出でない").into());
                        }
                    }
                    // 軽量フィルタ: 実際の左右オペランド評価が一致する Source のみ厳密検査へ進む。
                    if !self.has_operand_evaluation(graph, limit, lhs, bindings, node.arguments[0])?
                        || !self.has_operand_evaluation(
                            graph,
                            limit,
                            rhs,
                            bindings,
                            node.arguments[1],
                        )?
                    {
                        return Err(
                            internal!("残差の左右に同じ束縛・値 Ref の元子評価がない").into()
                        );
                    }
                    if source.arguments != self.source_arguments(graph, *span, bindings)? {
                        return Err(internal!("残差の 数値等号 Source の引数と束縛が違う").into());
                    }
                    self.validate_at(graph, source, source_index)?;
                    let analysis = self.resolve_analysis(
                        graph,
                        self.analyze_source(graph, *span, bindings)?,
                        &node.arguments,
                    )?;
                    if analysis.known_value != Some(Scalar::Bool(left == right))
                        || !node.support.same_facts(&analysis.support, &self.control)?
                        || analysis.scope != node.scope
                        || analysis.scalar_scope.as_ref() != Some(&node.scope)
                    {
                        return Err(internal!(
                            "残差の支持・Scope・等号値が元 Source の実入力と違う"
                        )
                        .into());
                    }
                    for (operand, argument) in [lhs, rhs].into_iter().zip(&node.arguments) {
                        self.tick()?;
                        let expected =
                            self.analyze_source(graph, law.exprs()[operand].span, bindings)?;
                        if expected.known_value.as_ref() != Some(graph.scalar(*argument)?) {
                            return Err(
                                internal!("残差の左右に同じ束縛・値 Ref の元子評価がない").into()
                            );
                        }
                        self.tick()?;
                    }
                    Ok(analysis)
                })();
                match candidate {
                    Ok(analysis) => {
                        self.tick()?;
                        return Ok(analysis);
                    }
                    Err(ValidationFailure::Stop(reason)) => {
                        return Err(ValidationFailure::Stop(reason));
                    }
                    Err(ValidationFailure::Internal(_)) => {}
                    Err(failure @ ValidationFailure::UnsupportedExpression { .. }) => {
                        return Err(failure);
                    }
                }
                self.tick()?;
            }
            self.tick()?;
            Err(internal!("残差に既出の 数値等号 Source・元左右評価の証人がない").into())
        })
    }
    fn has_operand_evaluation(
        &self,
        graph: &Graph,
        limit: usize,
        operand: usize,
        bindings: &[Binding],
        argument: NodeRef,
    ) -> Result<bool, ValidationFailure> {
        self.tick()?;
        let span = self.indexes.inputs.law().exprs()[operand].span;
        let expected_ty = NodeType::Evaluation(
            self.indexes
                .inputs
                .law()
                .expr_type(operand)
                .ok_or(internal!("元子評価の型がない"))?
                .clone(),
        );
        let current = self.current_context(graph);
        for index in self.context_candidates_range(graph, argument.0 + 1, limit)? {
            let node = &graph.nodes[index];
            self.tick()?;
            let Some(Payload::Evaluation {
                expression,
                bindings: actual_bindings,
                value,
                ..
            }) = &node.payload
            else {
                self.tick()?;
                continue;
            };
            if graph.context_at(index) != current
                || node.ty != expected_ty
                || actual_bindings != bindings
                || *value != Some(argument)
                || expression.0 >= index
                || argument.0 >= index
                || !matches!(&graph.get(*expression)?.payload, Some(Payload::Expression { location: Location::Law { span: actual }, .. }) if *actual == span)
            {
                self.tick()?;
                continue;
            }
            // payload/引数の全ての辺を元子の挿入位置より前に確認してから再検査する。
            // Scalar -> 子 Evaluation -> 引数 Scalar の位置は厳密に減少する。
            match self.recheck_evaluation(graph, NodeRef(index)) {
                Ok(()) => {
                    self.tick()?;
                    return Ok(true);
                }
                Err(ValidationFailure::Stop(reason)) => {
                    return Err(ValidationFailure::Stop(reason));
                }
                Err(ValidationFailure::Internal(_)) => {}
                Err(failure @ ValidationFailure::UnsupportedExpression { .. }) => {
                    return Err(failure);
                }
            }
            self.tick()?;
        }
        self.tick()?;
        Ok(false)
    }
    /// Bool 論理値の arguments は元の子 Evaluation。欠測を通常 Scalar にしない。
    /// 元 AST・実入力から期待値/支持/Scope を独立に求め、既出の各子も再検査する。
    fn logic_source_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<SourceAnalysis, ValidationFailure> {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            self.tick()?;
            let Rule::Input {
                kind: "law",
                location: Location::Law { span },
            } = &node.rule
            else {
                return Err(internal!("Bool 論理値が元 Law 式を持たない").into());
            };
            let id = *self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(span)
                .ok_or(internal!("Bool 論理値の元 AST がない"))?;
            let law = self.indexes.inputs.law();
            let operands = match law.exprs()[id].kind {
                ExprKind::Unary {
                    op: UnOp::Not,
                    operand,
                } => vec![operand],
                ExprKind::Binary { op, lhs, rhs } if is_boolean_binary(op) => vec![lhs, rhs],
                _ => return Err(internal!("子 Evaluation から構成できる Bool 演算でない").into()),
            };
            if law.expr_type(id) != Some(&Type::Bool)
                || node.ty != NodeType::Value(Type::Bool)
                || node.arguments.len() != operands.len()
            {
                return Err(internal!("Bool 論理値の型・引数数が元演算と違う").into());
            }
            let mut bindings: Option<&[Binding]> = None;
            for (&reference, id) in node.arguments.iter().zip(operands) {
                self.tick()?;
                if reference.0 >= limit {
                    return Err(internal!("Bool 論理値の子 Evaluation が既出でない").into());
                }
                graph.expect(reference, &NodeType::Evaluation(Type::Bool))?;
                if graph.context_at(reference.0) != self.current_context(graph) {
                    return Err(internal!("Bool子が別frameに属する").into());
                }
                self.recheck_evaluation(graph, reference)?;
                let (expression, actual_bindings, _) = self.evaluation(graph, reference)?;
                self.source_matches(graph, expression, id)?;
                if bindings.is_some_and(|bindings| bindings != actual_bindings) {
                    return Err(internal!("Bool 論理値の左右で元束縛が違う").into());
                }
                bindings = Some(actual_bindings);
                self.tick()?;
            }
            let analysis = self.resolve_analysis(
                graph,
                self.analyze_source(
                    graph,
                    *span,
                    bindings.ok_or(internal!("Bool 論理値に子束縛がない"))?,
                )?,
                &node.arguments,
            )?;
            let Some(Scalar::Bool(value)) = node.scalar_payload() else {
                return Err(internal!("Bool 論理値が通常 Bool Scalar でない").into());
            };
            if analysis.known_value.as_ref() != Some(&Scalar::Bool(*value))
                || analysis.scalar_scope.as_ref() != Some(&node.scope)
                || !node.support.same_facts(&analysis.support, &self.control)?
            {
                return Err(internal!("Bool 論理値・支持・Scope が元 AST・実入力と違う").into());
            }
            self.tick()?;
            Ok(analysis)
        })
    }
    /// 輸送された参照値を元field・実owner・元式へ結び、支持を再構成する。
    fn object_field_support(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<Vec<Fact>, ValidationFailure> {
        let Some(actual) = node.scalar_payload() else {
            return Err(internal!("対象fieldの値がScalarでない").into());
        };
        let facts = node.support.materialize(&self.control)?;
        let mut position = facts
            .first()
            .ok_or(internal!("対象fieldの元支持がない"))?
            .clone();
        position.atom = None;
        let Some((expected, fact)) = self.object_field_value(&position)? else {
            return Err(internal!("対象fieldの輸送がない").into());
        };
        if node.rule != Rule::Construction("object_field")
            || node.ty != NodeType::Value(expected.ty())
            || actual != &expected
            || !node.support.matches_flat(&[fact.clone()], &self.control)?
        {
            return Err(internal!("対象fieldの型・値・原始支持が違う").into());
        }
        self.call_field_source(graph, node, limit)?;
        Ok(vec![fact])
    }
    // Scalar の支持も自己申告の集合を信じず、原始 leaf または実引数から復元する。
    fn scalar_support(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
        domain: Option<DomainEnumeration<'_>>,
    ) -> Result<Support, ValidationFailure> {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            self.tick()?;
            let Some(value) = node.scalar_payload() else {
                return Err(internal!("支持の依存先が通常値でない").into());
            };
            if matches!(node.rule, Rule::FieldValue { .. }) {
                self.validate_field_read(graph, node, limit)?;
                return Ok(Support::sum(vec![], [node.support.clone()]));
            }
            if self.finite_view_input(graph, node)? {
                return Ok(Support::sum(vec![], [node.support.clone()]));
            }
            for reference in &node.arguments {
                self.tick()?;
                if reference.0 >= limit {
                    return Err(internal!("値支持の引数が既出でない").into());
                }
                self.tick()?;
            }
            let support = match &node.rule {
                Rule::Input {
                    kind: "subject",
                    location: Location::ArchMap { pointer, .. },
                } => {
                    let Scalar::Subject {
                        snapshot,
                        subject,
                        entity,
                    } = value
                    else {
                        return Err(internal!("subject支持の値型").into());
                    };
                    let actual = self.indexes.subject(snapshot, subject)?;
                    if actual.pointer != *pointer
                        || actual.ty != *entity
                        || !node.arguments.is_empty()
                    {
                        return Err(internal!("subject支持の元入力不一致").into());
                    }
                    Support::sum(self.subject_support(value)?, [])
                }
                Rule::Input {
                    kind: "atom",
                    location: Location::ArchMap { pointer, .. },
                } => {
                    let [owner] = node.arguments.as_slice() else {
                        return Err(internal!("Atom支持のowner引数数が違う").into());
                    };
                    let Scalar::Subject {
                        snapshot, subject, ..
                    } = graph.scalar(*owner)?
                    else {
                        return Err(internal!("Atom支持のownerがRefでない").into());
                    };
                    let fact = self
                        .indexes
                        .atoms
                        .get(&(snapshot.as_str(), pointer.as_str()))
                        .ok_or(internal!("Atom支持の元入力位置がない"))?;
                    let field = self.indexes.field(
                        &self.state,
                        &fact.snapshot,
                        &fact.subject,
                        fact.field.as_ref().ok_or(internal!("Atom fieldがない"))?,
                    )?;
                    if self.indexes.observed_scalar(field, &self.control)?.as_ref() != Some(value) {
                        return Err(internal!("Atom支持の原始値が違う").into());
                    }
                    if subject != &fact.subject {
                        return Err(internal!("Atom支持のowner identity不一致").into());
                    }
                    Support::sum(vec![fact.clone()], [])
                }
                Rule::Input {
                    kind: "law",
                    location: Location::Law { span },
                } => {
                    if self.chain_field_occurrence(*span)?.is_some() {
                        Support::sum(
                            vec![self.chain_field_source_analysis(graph, node, limit)?.1],
                            [],
                        )
                    } else if let Some(&id) =
                        self.indexes.inputs.law().program().expressions.get(span)
                    {
                        match self.indexes.inputs.law().exprs()[id].kind {
                            ExprKind::Family { .. } => {
                                self.owned_family_scalar_analysis(graph, node, limit)?
                                    .support
                            }
                            ExprKind::Quant { .. } => {
                                self.quant_scalar(graph, node, limit)?.support
                            }
                            ExprKind::Comprehension { .. } => {
                                self.comprehension_source_analysis(graph, node, limit)?
                                    .support
                            }
                            ExprKind::Call { .. }
                                if self
                                    .named_view(
                                        *self
                                            .indexes
                                            .inputs
                                            .law()
                                            .program()
                                            .expressions
                                            .get(span)
                                            .ok_or(internal!("call ASTがない"))?,
                                    )?
                                    .is_some() =>
                            {
                                self.call_source_analysis(graph, node, limit)?.support
                            }
                            ExprKind::Let { .. } | ExprKind::If { .. } | ExprKind::Match { .. } => {
                                self.lexical_source_analysis(graph, node, limit)?.support
                            }
                            ExprKind::Binary { op, .. } if is_boolean_binary(op) => {
                                self.logic_source_analysis(graph, node, limit)?.support
                            }
                            ExprKind::Unary { op: UnOp::Not, .. } => {
                                self.logic_source_analysis(graph, node, limit)?.support
                            }
                            ExprKind::Dotted(_)
                                if data::expression(
                                    self.indexes.inputs.law(),
                                    *self
                                        .indexes
                                        .inputs
                                        .law()
                                        .program()
                                        .expressions
                                        .get(span)
                                        .ok_or(internal!("constructor元式がない"))?,
                                    &self.control,
                                )?
                                .is_none() =>
                            {
                                self.lexical_source_analysis(graph, node, limit)?.support
                            }
                            ExprKind::Dotted(_)
                            | ExprKind::Int(_)
                            | ExprKind::Bool(_)
                            | ExprKind::Binary { .. }
                            | ExprKind::Fn { .. }
                            | ExprKind::Tuple(_)
                            | ExprKind::ListLit { .. }
                            | ExprKind::SetLit { .. }
                            | ExprKind::None(_)
                            | ExprKind::Some(_)
                            | ExprKind::Unit
                            | ExprKind::Str(_)
                            | ExprKind::Index { .. }
                            | ExprKind::Call { .. }
                            | ExprKind::Unary { .. } => {
                                self.scalar_source_analysis(graph, node, limit)?.support
                            }
                            _ => return Err(internal!("値支持の未実装元式").into()),
                        }
                    } else {
                        self.lexical_source_analysis(graph, node, limit)?.support
                    }
                }
                Rule::Construction("evaluation") if matches!(value, Scalar::Bool(_)) => {
                    if node.arguments.len() != 2 {
                        return Err(internal!("含意値支持の構成入力数が違う").into());
                    }
                    let instance = node.arguments[0];
                    if self
                        .conditional_value(graph, instance, node.arguments[1])?
                        .map(Scalar::Bool)
                        .as_ref()
                        != Some(value)
                    {
                        return Err(internal!("含意値支持の元 guard/body 不一致").into());
                    }
                    let (body, guard) = self.application_at(graph, instance)?;
                    self.application_context(graph, body, guard)?.0
                }
                Rule::Construction("evaluation") => {
                    self.residual_source_analysis(graph, node, limit)?.support
                }
                Rule::Construction("object_field") => {
                    Support::sum(self.object_field_support(graph, node, limit)?, [])
                }
                Rule::Construction("domain") => {
                    self.domain_member(graph, node, limit, domain)?;
                    Support::sum(vec![], [node.support.clone()])
                }
                Rule::Construction("evidence") => {
                    self.quant_counter_parts(graph, node, limit)?;
                    Support::default()
                }
                Rule::Construction("proposition") => Support::default(),
                _ => return Err(internal!("値支持の導出規則がない").into()),
            };
            self.tick()?;
            Ok(Support::sum(vec![], [support]))
        })
    }
    /// 完成 Answer の必須検査。構造検査と、元 Request への意味上の帰属を一緒に確かめる。
    pub(crate) fn validate_answer(
        &self,
        graph: &Graph,
        request: &Request,
        answer: &Answer,
    ) -> Result<(), ValidationFailure> {
        if self.indexes.original_requests.is_some() {
            self.with_request_context(graph, request, || {
                let _architecture = self.enter_architecture(graph)?;
                self.validate_answer_current(graph, request, answer)
            })
        } else {
            self.validate_answer_current(graph, request, answer)
        }
    }
    fn validate_answer_current(
        &self,
        graph: &Graph,
        request: &Request,
        answer: &Answer,
    ) -> Result<(), ValidationFailure> {
        self.validation_graph_session(graph, || {
            self.tick()?;
            if let Some((base, pair)) = graph.completion_witness_base(answer)? {
                self.validate_answer_current(graph, request, &base)?;
                if !self.validate_local_completion_pair(graph, graph.get(pair)?, pair.0)? {
                    return Err(internal!("回答の補助補完対が局所証人でない").into());
                }
                let Some(Payload::CompletionPair { .. }) = &graph.get(pair)?.payload else {
                    unreachable!();
                };
                let seed_ref = graph.get(pair)?.arguments[0];
                self.local_completion_pair_matches_answer(graph, seed_ref, &base)?;
                return Ok(());
            }
            if super::request::shared_repair_request(request)
                || matches!(
                    request.kind,
                    QuestionKind::Build
                        | QuestionKind::Assemble
                        | QuestionKind::AssembleMap
                        | QuestionKind::Solve
                        | QuestionKind::Repair
                        | QuestionKind::Quotient
                        | QuestionKind::Localize
                        | QuestionKind::Diagnose
                        | QuestionKind::Map
                        | QuestionKind::Compose
                        | QuestionKind::Compare
                )
            {
                return self.with_request_context(graph, request, || {
                    if super::request::shared_repair_request(request) {
                        super::repair_problem::validate_answer(self, graph, request, answer)?;
                    } else if request.kind == QuestionKind::AssembleMap {
                        super::model_map_result::validate_answer(self, graph, request, answer)?;
                    } else if matches!(request.kind, QuestionKind::Build | QuestionKind::Assemble) {
                        super::build_result::validate_answer(self, graph, request, answer)?;
                    } else if matches!(request.kind, QuestionKind::Solve | QuestionKind::Repair) {
                        super::change_result::validate_answer(self, graph, request, answer)?;
                    } else if matches!(
                        request.kind,
                        QuestionKind::Localize | QuestionKind::Diagnose
                    ) {
                        super::local_result::validate_answer(self, graph, request, answer)?;
                    } else if request.kind == QuestionKind::Quotient {
                        super::quotient_result::validate_answer(self, graph, request, answer)?;
                    } else if request.kind == QuestionKind::Compose {
                        super::public_compose::validate_answer(self, graph, request, answer)?;
                    } else if request.kind == QuestionKind::Compare {
                        super::public_compare::validate_answer(self, graph, request, answer)?;
                    } else {
                        super::public_map::validate_answer(self, graph, request, answer)?;
                    }
                    for r in answer
                        .outputs
                        .values()
                        .chain(answer.claim.iter())
                        .chain(&answer.evidence)
                    {
                        self.validate_at(graph, graph.get(*r)?, r.0)?;
                    }
                    Ok(())
                });
            }
            if request.kind == QuestionKind::Needed {
                super::needed::validate_answer(graph, request, answer, &self.control)?;
                let reference = answer.outputs["plan"];
                return self.validate_at(graph, graph.get(reference)?, reference.0);
            }
            if let Some(expected) = self.unavailable_binding_answer(graph, request)? {
                graph.validate_answer(answer, request.kind == QuestionKind::Check)?;
                if answer != &expected {
                    return Err(
                        internal!("依存停止Answerが元Request・未生成出力・元理由と違う").into(),
                    );
                }
                return Ok(());
            }
            if answer
                .reasons
                .iter()
                .any(|reason| matches!(reason.kind, ReasonKind::DependencyBlocked { .. }))
            {
                return Err(internal!("未生成出力に接続しない依存停止理由").into());
            }
            if answer.outputs.is_empty()
                && let Some(plan) = self.family_plan(request)?
                && plan.dependent
            {
                return self
                    .validate_dependent_family_unknown(graph, request, answer, &plan)
                    .and_then(|accepted| {
                        if accepted {
                            Ok(())
                        } else {
                            Err(internal!("依存族の未決Answerに元owner欠測がない").into())
                        }
                    });
            }
            let evaluation = *answer
                .outputs
                .get("evaluation")
                .ok_or(internal!("完成Answerに元評価がない"))?;
            graph.get(evaluation)?;
            let context = graph.context_at(evaluation.0);
            if context.frame.is_some() || context.iteration.is_some() || context.instance.is_some()
            {
                return Err(internal!("Answerの返却評価がcallee frameに属する").into());
            }
            if !graph.requests.is_empty()
                && graph.requests.iter().position(|actual| actual == request)
                    != Some(context.request)
            {
                return Err(internal!("Answer返却評価が現在の元Requestに属さない").into());
            }
            let previous = self.state.context.scoped(Some(context));
            let old_cutoff = self.state.cutoff.scoped(graph.nodes.len());
            let result = (|| {
                let _architecture = self.enter_architecture(graph)?;
                self.validate_answer_in_context(graph, request, answer)
            })()
            .map_err(|failure| match failure {
                ValidationFailure::UnsupportedExpression { feature, .. } => {
                    ValidationFailure::Internal(internal!(format!(
                        "未対応元式の生成済みAnswerを照合できない: {feature}"
                    )))
                }
                other => other,
            });
            old_cutoff.restore();
            previous.restore();
            result
        })
    }
    pub(in crate::observed) fn with_request_context<T>(
        &self,
        graph: &Graph,
        request: &Request,
        run: impl FnOnce() -> Result<T, ValidationFailure>,
    ) -> Result<T, ValidationFailure> {
        let index = self
            .indexes
            .original_requests
            .and_then(|rs| rs.iter().position(|r| r == request))
            .ok_or(internal!("元Request contextがない"))?;
        let previous = self.state.context.scoped(Some(super::call::Context {
            request: index,
            frame: None,
            iteration: None,
            instance: None,
            case: None,
        }));
        let old_cutoff = self.state.cutoff.scoped(graph.nodes.len());
        let result = run();
        old_cutoff.restore();
        previous.restore();
        result
    }
    fn validate_answer_in_context(
        &self,
        graph: &Graph,
        request: &Request,
        answer: &Answer,
    ) -> Result<(), ValidationFailure> {
        graph.validate_answer(answer, request.kind == QuestionKind::Check)?;
        if answer.id != request.id {
            return Err(internal!("Answer ID が元Requestと違う").into());
        }
        let Selector::Declaration { name } = &request.head else {
            return Err(internal!("解決済みRequestのheadが宣言でない").into());
        };
        let declaration = self
            .indexes
            .inputs
            .law()
            .declarations()
            .get(name)
            .ok_or(internal!("Requestの元宣言がない"))?;
        let (params, body) = match (&request.kind, &declaration.signature) {
            (
                QuestionKind::Evaluate,
                archsig_input::law::model::Signature::View { params, body, .. },
            ) => (params, *body),
            (
                QuestionKind::Check,
                archsig_input::law::model::Signature::Law { params, body, .. },
            ) => (params, *body),
            _ => return Err(internal!("Request種別と元宣言が違う").into()),
        };
        if self.validate_universal_answer(graph, request, answer)? {
            return Ok(());
        }
        if self.validate_completion_answer(graph, request, answer)? {
            return Ok(());
        }
        if self.validate_family_answer(graph, request, answer)? {
            return Ok(());
        }
        let evaluation = *answer
            .outputs
            .get("evaluation")
            .ok_or(internal!("完成Answerに元評価がない"))?;
        let (expression, bindings, _) = self.evaluation(graph, evaluation)?;
        let source = if request.kind == QuestionKind::Check
            && let Some(&instance) = graph.get(evaluation)?.arguments.first()
            && graph.get(instance)?.ty == NodeType::LawInstance
        {
            let raw_body = self.instance_evaluation(graph, instance, evaluation)?;
            self.evaluation(graph, raw_body)?.0
        } else {
            expression
        };
        self.source_matches(graph, source, body)?;
        self.recheck_evaluation(graph, evaluation)?;
        if bindings.len() != params.len()
            || request
                .arguments
                .iter()
                .filter(|a| a.name.starts_with("bind."))
                .count()
                + self.object_view_binding_count()
                != params.len()
        {
            return Err(internal!("Requestの明示束縛数がAnswerと違う").into());
        }
        for (parameter, binding) in params.iter().zip(bindings) {
            self.tick()?;
            self.require_owned_binding(graph, request, parameter, binding.value)?;
            if parameter.name != binding.name || parameter.ty.erase() != binding.ty {
                return Err(internal!("Requestのparameter署名がAnswerと違う").into());
            }
            if self.object_view_binding(graph, parameter)?.is_some() {
                self.object_view_binding_matches(graph, parameter, binding.value)?;
                continue;
            }
            let key = format!("bind.{}", parameter.name);
            let mut selected = None;
            for argument in &request.arguments {
                self.tick()?;
                if argument.name == key {
                    if selected.is_some() {
                        return Err(internal!("Requestの束縛名が重複").into());
                    }
                    selected = Some(&argument.value);
                }
                self.tick()?;
            }
            if let Some(selector @ Selector::Answer { .. }) = selected {
                self.answer_binding_matches(graph, selector, binding.value, parameter.span)?;
                self.tick()?;
                continue;
            }
            let Some(Selector::Subject { snapshot, subject }) = selected else {
                return Err(internal!("完成Answerの元明示subject束縛がない").into());
            };
            let Scalar::Subject {
                snapshot: actual_snapshot,
                subject: actual_subject,
                entity,
            } = graph.scalar(binding.value)?
            else {
                return Err(internal!("Answer束縛が通常のRef値でない").into());
            };
            if actual_snapshot != snapshot
                || actual_subject != subject
                || &self.indexes.subject(snapshot, subject)?.ty != entity
            {
                return Err(internal!("Answer束縛がRequestのsubject identityと違う").into());
            }
            self.tick()?;
        }
        if request.kind == QuestionKind::Check {
            let claim = answer
                .claim
                .ok_or(internal!("完成check Answerにclaimがない"))?;
            let Some(Payload::Proposition { instance }) = &graph.get(claim)?.payload else {
                return Err(internal!("Requestのclaimが命題でない").into());
            };
            let Some(Payload::LawInstance {
                name: actual,
                bindings: instance_bindings,
                ..
            }) = &graph.get(*instance)?.payload
            else {
                return Err(internal!("RequestのclaimにLawInstanceがない").into());
            };
            if actual != name || instance_bindings != bindings {
                return Err(internal!("check AnswerのLawInstanceがRequestと違う").into());
            }
            self.instance_evaluation(graph, *instance, evaluation)?;
            self.validate_at(graph, graph.get(claim)?, claim.0)?;
        }
        self.tick()?;
        Ok(())
    }
    /// この段階で構成する数値組・射影・固定 rat の typed 子だけを返す。
    /// builtin callee は値でないため架空の型・Evaluation を付けない。
    fn builtin(&self, id: usize) -> Result<Option<&str>, ValidationFailure> {
        self.tick()?;
        let law = self.indexes.inputs.law();
        let ExprKind::Call { callee, .. } = law.program().nodes[id].kind else {
            return Ok(None);
        };
        Ok(match law.program().callees.get(&callee) {
            Some(archsig_input::law::ir::Callee::Builtin(name)) => Some(*name),
            _ => None,
        })
    }
    pub(crate) fn composite_children(
        &self,
        id: usize,
    ) -> Result<Option<Vec<usize>>, ValidationFailure> {
        self.tick()?;
        let law = self.indexes.inputs.law();
        let Some(ty) = law.expr_type(id) else {
            return Ok(None);
        };
        if !data::supported(ty, law, &self.control)? {
            return Err(ValidationFailure::UnsupportedExpression {
                location: Location::Law {
                    span: law.program().nodes[id].span,
                },
                feature: "未対応payload・型の構成".into(),
            });
        }
        if let Some((_, args)) = data::expression(law, id, &self.control)? {
            return Ok(Some(args));
        }
        let children = match &law.program().nodes[id].kind {
            ExprKind::Fn { .. } | ExprKind::Unit | ExprKind::Str(_) | ExprKind::None(_) => {
                Some(vec![])
            }
            ExprKind::Tuple(items)
            | ExprKind::ListLit { items, .. }
            | ExprKind::SetLit { items, .. } => Some(items.clone()),
            ExprKind::Index { base, .. } | ExprKind::Some(base) => Some(vec![*base]),
            ExprKind::Call { callee, args }
                if matches!(law.expr_type(*callee), Some(Type::Map(..))) =>
            {
                if args.len() != 1 {
                    return Err(internal!("Map適用の元引数数が違う").into());
                }
                Some(vec![*callee, args[0]])
            }
            ExprKind::Call { callee, args }
                if matches!(law.expr_type(*callee), Some(Type::Term(..))) =>
            {
                Some(
                    std::iter::once(*callee)
                        .chain(args.iter().copied())
                        .collect(),
                )
            }
            ExprKind::Call { args, .. } if self.builtin(id)?.is_some() => Some(args.clone()),
            _ => None,
        };
        self.tick()?;
        Ok(children)
    }
    pub(crate) fn composite_value(
        &self,
        id: usize,
        values: &[Scalar],
    ) -> Result<Option<Scalar>, ValidationFailure> {
        self.tick()?;
        let law = self.indexes.inputs.law();
        let children = self
            .composite_children(id)?
            .ok_or(internal!("数値構成の元式が未対応"))?;
        if children.len() != values.len() {
            return Err(internal!("数値構成の引数数が元式と違う").into());
        }
        for (&child, value) in children.iter().zip(values) {
            self.tick()?;
            if law.expr_type(child) != Some(&value.ty()) {
                return Err(internal!("数値構成の引数型が元式と違う").into());
            }
            data::check(value, law, &self.control)?;
            self.tick()?;
        }
        if let ExprKind::Call { callee, .. } = &law.exprs()[id].kind
            && matches!(law.expr_type(*callee), Some(Type::Map(..)))
        {
            return data::map_apply(&values[0], &values[1], law, &self.control);
        }
        if let ExprKind::Call { callee, .. } = &law.exprs()[id].kind
            && matches!(law.expr_type(*callee), Some(Type::Term(..)))
        {
            let Some(Scalar::Term(term)) = values.first() else {
                return Err(internal!("Term適用calleeの元値が違う").into());
            };
            return Ok(Some(term.apply(&values[1..], law, &self.control).map_err(
                |failure| match failure {
                    ValidationFailure::UnsupportedExpression { feature, .. } => {
                        ValidationFailure::UnsupportedExpression {
                            location: Location::Law {
                                span: law.exprs()[id].span,
                            },
                            feature,
                        }
                    }
                    other => other,
                },
            )?));
        }
        let value = if let Some((constructor, _)) = data::expression(law, id, &self.control)? {
            let Type::Data(family) = law.expr_type(id).ok_or(internal!("Data構成型がない"))?
            else {
                return Err(internal!("Data構成型が違う").into());
            };
            Scalar::Data {
                constructor: crate::observed::result::DataConstructor::new(family, constructor)?,
                args: values.to_vec(),
            }
        } else {
            match &law.exprs()[id].kind {
                ExprKind::Fn { .. } => Scalar::Term(Box::new(super::term::Term::from_law(
                    law,
                    self.indexes.inputs.sources().law().bytes(),
                    id,
                    &self.control,
                )?)),
                ExprKind::Unit => Scalar::Unit,
                ExprKind::Str(text) => Scalar::Text(text.clone()),
                ExprKind::Tuple(_) => Scalar::Tuple(values.to_vec()),
                ExprKind::ListLit { .. } => {
                    let Type::List(element) = law.expr_type(id).ok_or(internal!("List型がない"))?
                    else {
                        return Err(internal!("List構成型が違う").into());
                    };
                    Scalar::List {
                        element: (**element).clone(),
                        items: values.to_vec(),
                    }
                }
                ExprKind::SetLit { .. } => {
                    let Type::Set(element) = law.expr_type(id).ok_or(internal!("Set型がない"))?
                    else {
                        return Err(internal!("Set構成型が違う").into());
                    };
                    data::set((**element).clone(), values, &self.control)?
                }
                ExprKind::None(_) | ExprKind::Some(_) => {
                    let Type::Option(element) =
                        law.expr_type(id).ok_or(internal!("Option型がない"))?
                    else {
                        return Err(internal!("Option構成型が違う").into());
                    };
                    Scalar::Option {
                        element: (**element).clone(),
                        value: values.first().cloned().map(Box::new),
                    }
                }
                ExprKind::Index { index, .. } => {
                    let Scalar::Tuple(items) = &values[0] else {
                        return Err(internal!("数値射影元が Tuple でない").into());
                    };
                    items
                        .get(*index)
                        .ok_or(internal!("数値射影位置の内部不整合"))?
                        .clone()
                }
                ExprKind::Call { .. } => match self
                    .builtin(id)?
                    .ok_or(internal!("固定演算がない"))?
                {
                    "path" | "then" => {
                        return Ok(self.path_operation(id, values)?.value);
                    }
                    name @ ("identity" | "source" | "target") => {
                        let span = law.exprs()[id].span;
                        let mut reading = None;
                        for declaration in law.declarations().values() {
                            self.tick()?;
                            if declaration.span.0 <= span.0 && span.1 <= declaration.span.1 {
                                if reading.replace(declaration.reading.as_str()).is_some() {
                                    return Err(internal!("Path 演算の元宣言が一意でない").into());
                                }
                            }
                        }
                        super::path_value::construct(
                            name,
                            reading.ok_or(internal!("Path 演算の元 reading がない"))?,
                            values,
                            &self.control,
                        )?
                    }
                    "rat" => {
                        if values.len() != 2 {
                            return Err(internal!("rat arityが違う").into());
                        };
                        numeric::rational(&values[0], &values[1], &self.control)?
                    }
                    name => data::aggregate(
                        name,
                        values.first().ok_or(internal!("count/sum引数がない"))?,
                        &self.control,
                    )?,
                },
                _ => return Err(internal!("元数値構成がない").into()),
            }
        };
        if law.expr_type(id) != Some(&value.ty()) {
            return Err(internal!("数値構成の結果型が元式と違う").into());
        }
        data::check(&value, law, &self.control)?;
        self.tick()?;
        Ok(Some(value))
    }
    // 自己申告の node.scope へ依存せず、元宣言・束縛と原始 slot から再構成する。
    fn source_scope(
        &self,
        graph: &Graph,
        span: (usize, usize),
        bindings: &[Binding],
    ) -> Result<Scope, ValidationFailure> {
        self.analyze_source(graph, span, bindings)
            .map(|analysis| analysis.scope)
    }
    /// 型検査した実Dottedの各prefixを、元binderとfield署名から復元する。
    pub(crate) fn dotted_prefixes(
        &self,
        id: usize,
    ) -> Result<Vec<DottedPrefix>, ValidationFailure> {
        self.tick()?;
        if let Some(prefixes) = self.results.dotted_inputs.borrow().types.get(&id).cloned() {
            self.tick()?;
            return Ok(prefixes);
        }
        let prefixes = self.dotted_prefixes_uncached(id)?;
        // 最終停止点まで成功した入力照合だけをcommitする。
        self.tick()?;
        self.results
            .dotted_inputs
            .borrow_mut()
            .types
            .insert(id, prefixes.clone());
        Ok(prefixes)
    }
    fn dotted_prefixes_uncached(&self, id: usize) -> Result<Vec<DottedPrefix>, ValidationFailure> {
        self.tick()?;
        let law = self.indexes.inputs.law();
        let expression = law
            .exprs()
            .get(id)
            .ok_or(internal!("prefixの元ASTがない"))?;
        let ExprKind::Dotted(parts) = &expression.kind else {
            return Err(internal!("prefixの元ASTがDottedでない").into());
        };
        let original_ty = law
            .expr_type(id)
            .ok_or(internal!("prefixの元Dottedが未型検査"))?;
        let &indexed = self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(&expression.span)
            .ok_or(internal!("prefixの元出現がspan索引にない"))?;
        // 量化の区切り候補は同じ元token列を複数のarena IDへ構文解析する。
        // 選択ASTのIDとspan索引の代表IDが違っても、name/span/tokを含む
        // Dotted全体と型が完全一致するときだけ同じ元出現として扱う。
        if law.exprs()[indexed].kind != expression.kind
            || law.expr_type(indexed) != Some(original_ty)
        {
            return Err(internal!("prefixの型検査済み元token列・型がspan索引と違う").into());
        }
        let first = parts.first().ok_or(internal!("prefixの元Dottedが空"))?;
        let lexical = law.program().nodes[id]
            .lexical
            .as_ref()
            .ok_or(internal!("prefixの先頭が元束縛でない"))?;
        let mut result = vec![(first.span, lexical.ty.erase())];
        for projection in &lexical.projections {
            self.tick()?;
            result.push(((first.span.0, projection.span.1), projection.ty.erase()));
            self.tick()?;
        }
        if result.last().map(|(_, ty)| ty) != Some(original_ty) {
            return Err(internal!("prefixの最終型が元Dottedと違う").into());
        }
        self.tick()?;
        Ok(result)
    }
    // byteの任意部分文字列ではなく、元token列の先頭から実token末尾までだけを採る。
    fn dotted_prefix(
        &self,
        span: (usize, usize),
    ) -> Result<Option<(usize, usize)>, ValidationFailure> {
        self.tick()?;
        if let Some(found) = self
            .results
            .dotted_inputs
            .borrow()
            .occurrences
            .get(&span)
            .copied()
        {
            self.tick()?;
            return Ok(found);
        }
        let found = self.dotted_prefix_uncached(span)?;
        self.tick()?;
        self.results
            .dotted_inputs
            .borrow_mut()
            .occurrences
            .insert(span, found);
        Ok(found)
    }
    fn dotted_prefix_uncached(
        &self,
        span: (usize, usize),
    ) -> Result<Option<(usize, usize)>, ValidationFailure> {
        let mut found: Option<(usize, usize)> = None;
        for &(id, count) in self
            .indexes
            .inputs
            .law()
            .program()
            .dotted_candidates
            .get(&span)
            .into_iter()
            .flatten()
        {
            self.tick()?;
            let expression = &self.indexes.inputs.law().exprs()[id];
            if self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(&expression.span)
                == Some(&id)
                && let ExprKind::Dotted(parts) = &expression.kind
                && let Some(first) = parts.first()
                && first.span.0 == span.0
                && parts
                    .get(count - 1)
                    .is_some_and(|part| part.span.1 == span.1)
                && data::expression(self.indexes.inputs.law(), id, &self.control)?.is_none()
            {
                if let Some((previous, previous_count)) = found {
                    let ExprKind::Dotted(previous_parts) =
                        &self.indexes.inputs.law().exprs()[previous].kind
                    else {
                        return Err(internal!("prefixの代表が元Dottedでない").into());
                    };
                    // 区切り候補の短いDottedと長いDottedが同じ先頭を
                    // 共有しても、実token列と元型が一致するprefixだけを併合する。
                    if previous_count != count
                        || previous_parts[..count] != parts[..count]
                        || self.dotted_prefixes(previous)?[count - 1].1
                            != self.dotted_prefixes(id)?[count - 1].1
                    {
                        return Err(internal!("prefixの元token列・型が一意でない").into());
                    }
                    if previous_parts.len() < parts.len() {
                        found = Some((id, count));
                    }
                } else {
                    found = Some((id, count));
                }
            }
            self.tick()?;
        }
        Ok(found)
    }
    // 元byteの綴りだけでなく、採用・型検査済みDottedの実先頭出現へ戻る。
    // 単独名は全体のSource、field読みの先頭名だけがfragmentとして使える。
    fn name_token(&self, span: (usize, usize)) -> Result<&str, ValidationFailure> {
        self.find_name_token(span)?
            .ok_or_else(|| internal!("fragment が元Dottedの先頭tokenでない").into())
    }
    // 非一致だけをNoneとし、停止と元出現の不整合は任意照合でも伝播する。
    fn find_name_token(&self, span: (usize, usize)) -> Result<Option<&str>, ValidationFailure> {
        let mut name = None;
        let law = self.indexes.inputs.law();
        // Program::build indexes every prefix of every typed Dotted, including
        // constructor and rejected short parser candidates. A real first token
        // is therefore present under its exact span; canonical selection stays
        // below, just as in the full-arena lookup.
        #[cfg(test)]
        if let Some(context) = self.state.optional_name_context.get()
            && let Some(observer) = self.state.name_token_observer.borrow_mut().as_mut()
        {
            observer(span, context);
        }
        self.tick()?;
        for &(id, _) in law
            .program()
            .dotted_candidates
            .get(&span)
            .into_iter()
            .flatten()
        {
            self.tick()?;
            let expression = &law.exprs()[id];
            if law.expr_type(id).is_some()
                && self
                    .indexes
                    .inputs
                    .law()
                    .program()
                    .expressions
                    .get(&expression.span)
                    == Some(&id)
                && let ExprKind::Dotted(parts) = &expression.kind
                && let Some(first) = parts.first()
                && first.span == span
            {
                if name.is_some_and(|actual| actual != first.name.as_str()) {
                    return Err(internal!("名前tokenの元出現が一意でない").into());
                }
                name = Some(first.name.as_str());
            }
            self.tick()?;
        }
        Ok(name)
    }
    fn enclosing_matches(
        &self,
        span: (usize, usize),
    ) -> Result<Vec<(usize, usize)>, ValidationFailure> {
        #[cfg(any(test, feature = "test-support"))]
        let skip_index = self.control.has_probe();
        #[cfg(not(any(test, feature = "test-support")))]
        let skip_index = false;
        if !skip_index {
            self.tick()?;
            return Ok(self.indexes.law_index.enclosing_matches(span));
        }
        let law = self.indexes.inputs.law();
        let mut result = Vec::new();
        for (id, expr) in law.exprs().iter().enumerate() {
            self.tick()?;
            let ExprKind::Match { arms, .. } = &expr.kind else {
                continue;
            };
            if law.expr_type(id).is_none()
                || self
                    .indexes
                    .inputs
                    .law()
                    .program()
                    .expressions
                    .get(&expr.span)
                    != Some(&id)
            {
                continue;
            }
            for (arm, branch) in arms.iter().enumerate() {
                self.tick()?;
                let body = law.exprs()[branch.body].span;
                if body.0 <= span.0 && span.1 <= body.1 {
                    result.push((id, arm));
                }
            }
        }
        result.sort_by_key(|(id, _)| law.exprs()[*id].span.0);
        Ok(result)
    }
    pub(crate) fn pattern_binding(
        &self,
        span: (usize, usize),
        name: &str,
    ) -> Result<Option<(usize, usize, data::Binder)>, ValidationFailure> {
        if self.name_token(span)? != name {
            return Err(internal!("pattern binderの実使用tokenが違う").into());
        }
        let mut found = None;
        for (actual, origin) in self.lexical_context(span)? {
            self.tick()?;
            if actual == name
                && let LexicalOrigin::Pattern {
                    matching,
                    arm,
                    binder,
                } = origin
            {
                if found.is_some() {
                    return Err(internal!("pattern binderが重複する").into());
                }
                found = Some((matching, arm, binder));
            }
        }
        Ok(found)
    }
    // lexical RHS/scrutinee は元 AST の位置で生成所属を決める。内包の外で
    // 完成した値を反復内へ移さず、当該式を含まない反復だけを親へ戻す。
    // call frame は越えず、同値ノードや任意祖先を代用することもない。
    fn lexical_evaluation_context(
        &self,
        graph: &Graph,
        id: usize,
    ) -> Result<super::call::Context, ValidationFailure> {
        let span = self.indexes.inputs.law().exprs()[id].span;
        let mut context = self.current_context(graph);
        while let Some(index) = context.iteration {
            self.tick()?;
            let record = graph
                .iterations
                .get(index)
                .ok_or(internal!("lexical反復元がない"))?;
            if record.caller.case != context.case
                || record.caller.instance != context.instance
                || record.caller.request != context.request
                || record.caller.frame != context.frame
                || record
                    .caller
                    .iteration
                    .is_some_and(|parent| parent >= index)
            {
                return Err(internal!("lexical反復の親Request/frame/先行性が違う").into());
            }
            self.iteration_input(graph, index)?;
            let comp = *self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(&self.expression_span(graph, record.source)?)
                .ok_or(internal!("lexical反復の元ASTがない"))?;
            let (_, bodies) = self.iteration_syntax(comp)?;
            if bodies.into_iter().any(|child| {
                let body = self.indexes.inputs.law().exprs()[child].span;
                body.0 <= span.0 && span.1 <= body.1
            }) {
                return Ok(context);
            }
            context = record.caller;
        }
        Ok(context)
    }
    fn actual_evaluation(
        &self,
        graph: &Graph,
        id: usize,
        bindings: &[Binding],
    ) -> Result<NodeRef, ValidationFailure> {
        let reference = self.actual_evaluation_reference(graph, id, bindings)?;
        self.recheck_evaluation(graph, reference)?;
        Ok(reference)
    }

    /// 既出producerの位置だけを選ぶ。数学の再検査はraw callerの責務。
    fn actual_evaluation_reference(
        &self,
        graph: &Graph,
        id: usize,
        bindings: &[Binding],
    ) -> Result<NodeRef, ValidationFailure> {
        let context = self.lexical_evaluation_context(graph, id)?;
        let limit = self.state.cutoff.get().min(graph.nodes.len());
        let mut found = None;
        for index in self.context_candidates_for(graph, context, limit)? {
            self.tick()?;
            if graph.context_at(index) != context {
                continue;
            }
            let node = graph.get(NodeRef(index))?;
            let Some(Payload::Evaluation {
                expression,
                bindings: actual,
                ..
            }) = &node.payload
            else {
                continue;
            };
            // Law適用/族集約は、元bodyを実評価したproducerではない。
            // true guardのwrapperもNAの未評価bodyも、このAST候補へ混ぜない。
            if let Some(&instance) = node.arguments.first()
                && graph.get(instance)?.ty == NodeType::LawInstance
            {
                continue;
            }
            let Some(Payload::Expression {
                location: Location::Law { span: actual_span },
                ..
            }) = &graph.get(*expression)?.payload
            else {
                // native Transformは元AST spanを持たない。結果の照合は適用側で行う。
                continue;
            };
            if actual == bindings && *actual_span == self.indexes.inputs.law().exprs()[id].span {
                // 全称rootの内部pointwise評価は、外側ASTへ返すwholeの実producer
                // ではない。元template/Domain/Source辺から再検査したrootだけを除く。
                if self.universal_internal_root_evaluation(graph, NodeRef(index))? {
                    continue;
                }
                if found.is_some() {
                    return Err(internal!("同じ元式・Contextの実評価が一意でない").into());
                }
                found = Some(NodeRef(index));
            }
        }
        let reference = found.ok_or(internal!("元scrutineeの既出実Evaluationがない"))?;
        Ok(reference)
    }
    fn lexical_argument(
        &self,
        graph: &Graph,
        span: (usize, usize),
        name: &str,
        bindings: &[Binding],
    ) -> Result<Option<NodeRef>, ValidationFailure> {
        self.lexical_rhs(span, name)?
            .map(|rhs| self.actual_evaluation(graph, rhs, bindings))
            .transpose()
    }
    pub(crate) fn pattern_argument(
        &self,
        graph: &Graph,
        span: (usize, usize),
        name: &str,
        bindings: &[Binding],
    ) -> Result<Option<(NodeRef, Scalar)>, ValidationFailure> {
        let Some((matching, arm, binder)) = self.pattern_binding(span, name)? else {
            return Ok(None);
        };
        let ExprKind::Match { scrutinee, .. } = self.indexes.inputs.law().exprs()[matching].kind
        else {
            unreachable!()
        };
        let input = self.actual_evaluation(graph, scrutinee, bindings)?;
        let value = self
            .evaluation(graph, input)?
            .2
            .ok_or(internal!("未知scrutineeにpattern binderがある"))?;
        if data::select(
            self.indexes.inputs.law(),
            matching,
            Some(graph.scalar(value)?),
            &self.control,
        )? != Some(arm)
        {
            return Err(internal!("binderが選択されないarmに属する").into());
        }
        let value = data::project(graph.scalar(value)?, &binder.path, &self.control)?;
        if value.ty() != binder.ty {
            return Err(internal!("binder元型がpathと違う").into());
        }
        Ok(Some((input, value)))
    }
    /// 実値がない場合も、現在入力の部分Dataから束縛不要の枝だけを確定する。
    pub(crate) fn select_match_arm(
        &self,
        graph: &Graph,
        id: usize,
        bindings: &[Binding],
        known: Option<&Scalar>,
        source: NodeRef,
    ) -> Result<Option<usize>, ValidationFailure> {
        if known.is_some() {
            return data::select(self.indexes.inputs.law(), id, known, &self.control);
        }
        let ExprKind::Match { scrutinee, arms } = &self.indexes.inputs.law().exprs()[id].kind
        else {
            return Err(internal!("選択元がmatchでない").into());
        };
        let analyze = || {
            self.analyze_source(
                graph,
                self.indexes.inputs.law().exprs()[*scrutinee].span,
                bindings,
            )
        };
        let analysis = if self.universal_source_root(graph, source)?.is_some() {
            self.with_universal(self.universal_source_context(graph, source)?, analyze)?
        } else {
            analyze()?
        };
        if analysis.condition_failed || analysis.condition_pending {
            return Ok(None);
        }
        let selected = if let Some(value) = &analysis.known_value {
            data::select(self.indexes.inputs.law(), id, Some(value), &self.control)?
        } else if let Some(value) = &analysis.symbolic {
            data::select_partial(
                arms,
                value.as_ref(),
                &self.control,
                &super::term::affine::Value::data_parts,
                &|span, c| data::resolved(self.indexes.inputs.law(), span, c),
            )?
            .map(|(arm, _)| arm)
        } else {
            None
        };
        let Some(arm) = selected else { return Ok(None) };
        let ty = self
            .indexes
            .inputs
            .law()
            .expr_type(*scrutinee)
            .ok_or(internal!("matchの元型がない"))?;
        Ok(data::binders(
            &arms[arm].pattern,
            ty,
            self.indexes.inputs.law(),
            &self.control,
        )?
        .is_empty()
        .then_some(arm))
    }
    // lexical scope は元 binder の body 範囲から復元する。右辺自身や同名の別出現を
    // 束縛としない。静的検査済みの shadowing 禁止により、外→内の順は一意になる。
    fn lexical_context(
        &self,
        span: (usize, usize),
    ) -> Result<Vec<(String, LexicalOrigin)>, ValidationFailure> {
        #[cfg(any(test, feature = "test-support"))]
        let skip_index = self.control.has_probe();
        #[cfg(not(any(test, feature = "test-support")))]
        let skip_index = false;
        if !skip_index {
            self.tick()?;
            if self.indexes.law_index.is_lexical_empty() {
                return Ok(Vec::new());
            }
            let law = self.indexes.inputs.law();
            let mut enclosing = Vec::new();
            for entry in self.indexes.law_index.binders() {
                match &entry.kind {
                    law_index::BinderKind::Quant {
                        id,
                        body_span,
                        type_domain,
                    } => {
                        if body_span.0 <= span.0 && span.1 <= body_span.1 {
                            let symbolic = if let Some(ty) = type_domain {
                                self.universal_symbolic_type(ty)?
                            } else if matches!(
                                &law.exprs()[*id].kind,
                                ExprKind::Quant {
                                    split: archsig_input::law::ast::QuantSplit::Fixed {
                                        domain: archsig_input::law::ast::QuantDomain::Type(_),
                                        ..
                                    },
                                    ..
                                }
                            ) {
                                return Err(internal!("元量化binder型がない").into());
                            } else {
                                false
                            };
                            enclosing.push((
                                entry.span_start,
                                entry.name.clone(),
                                if symbolic {
                                    LexicalOrigin::Universal(*id)
                                } else {
                                    LexicalOrigin::Iteration(*id)
                                },
                            ));
                        }
                    }
                    law_index::BinderKind::Comprehension { id, spans } => {
                        if spans.iter().any(|b| b.0 <= span.0 && span.1 <= b.1) {
                            enclosing.push((
                                entry.span_start,
                                entry.name.clone(),
                                LexicalOrigin::Iteration(*id),
                            ));
                        }
                    }
                    law_index::BinderKind::Let {
                        value_id,
                        body_span,
                    } => {
                        if body_span.0 <= span.0 && span.1 <= body_span.1 {
                            enclosing.push((
                                entry.span_start,
                                entry.name.clone(),
                                LexicalOrigin::Let(*value_id),
                            ));
                        }
                    }
                }
            }
            for (matching, arm) in self.indexes.law_index.enclosing_matches(span) {
                let ExprKind::Match { scrutinee, arms } = &law.exprs()[matching].kind else {
                    unreachable!()
                };
                for binder in data::binders(
                    &arms[arm].pattern,
                    law.expr_type(*scrutinee)
                        .ok_or(internal!("pattern元型がない"))?,
                    law,
                    &self.control,
                )? {
                    enclosing.push((
                        law.exprs()[matching].span.0,
                        binder.name.clone(),
                        LexicalOrigin::Pattern {
                            matching,
                            arm,
                            binder,
                        },
                    ));
                }
            }
            if enclosing.is_empty() {
                return Ok(Vec::new());
            }
            enclosing.sort_by_key(|(start, _, _)| *start);
            return Ok(enclosing
                .into_iter()
                .map(|(_, name, rhs)| (name, rhs))
                .collect());
        }
        let mut enclosing = Vec::new();
        let law = self.indexes.inputs.law();
        for (id, expression) in law.exprs().iter().enumerate() {
            self.tick()?;
            if let ExprKind::Quant {
                var,
                split: archsig_input::law::ast::QuantSplit::Fixed { domain: _, body },
                ..
            } = &expression.kind
                && law.expr_type(id).is_some()
                && self
                    .indexes
                    .inputs
                    .law()
                    .program()
                    .expressions
                    .get(&expression.span)
                    == Some(&id)
                && law.exprs()[*body].span.0 <= span.0
                && span.1 <= law.exprs()[*body].span.1
            {
                let symbolic = matches!(
                    &expression.kind,
                    ExprKind::Quant {
                        split: archsig_input::law::ast::QuantSplit::Fixed {
                            domain: archsig_input::law::ast::QuantDomain::Type(_),
                            ..
                        },
                        ..
                    }
                ) && self.universal_symbolic_type(
                    law.quantifier_types()[id]
                        .as_ref()
                        .ok_or(internal!("元量化binder型がない"))?,
                )?;
                enclosing.push((
                    expression.span.0,
                    var.name.clone(),
                    if symbolic {
                        LexicalOrigin::Universal(id)
                    } else {
                        LexicalOrigin::Iteration(id)
                    },
                ));
            }
            if let ExprKind::Comprehension {
                elem, var, filter, ..
            } = &expression.kind
                && law.expr_type(id).is_some()
                && self
                    .indexes
                    .inputs
                    .law()
                    .program()
                    .expressions
                    .get(&expression.span)
                    == Some(&id)
                && std::iter::once(*elem).chain(*filter).any(|child| {
                    let body = law.exprs()[child].span;
                    body.0 <= span.0 && span.1 <= body.1
                })
            {
                enclosing.push((
                    expression.span.0,
                    var.name.clone(),
                    LexicalOrigin::Iteration(id),
                ));
            }
            if let ExprKind::Let { name, value, body } = &expression.kind {
                let body_span = law.exprs()[*body].span;
                let rhs_span = law.exprs()[*value].span;
                // arena には構文解析の未採用候補もある。型検査した実出現だけを
                // lexical binder とし、Source が使う span 索引との同一性も確かめる。
                if law.expr_type(id).is_some()
                    && law.expr_type(*value).is_some()
                    && law.expr_type(*body).is_some()
                    && self
                        .indexes
                        .inputs
                        .law()
                        .program()
                        .expressions
                        .get(&expression.span)
                        == Some(&id)
                    && self
                        .indexes
                        .inputs
                        .law()
                        .program()
                        .expressions
                        .get(&body_span)
                        == Some(body)
                    && self
                        .indexes
                        .inputs
                        .law()
                        .program()
                        .expressions
                        .get(&rhs_span)
                        == Some(value)
                    && body_span.0 <= span.0
                    && span.1 <= body_span.1
                {
                    enclosing.push((
                        expression.span.0,
                        name.name.clone(),
                        LexicalOrigin::Let(*value),
                    ));
                }
            }
            self.tick()?;
        }
        for (matching, arm) in self.enclosing_matches(span)? {
            let ExprKind::Match { scrutinee, arms } = &law.exprs()[matching].kind else {
                unreachable!()
            };
            for binder in data::binders(
                &arms[arm].pattern,
                law.expr_type(*scrutinee)
                    .ok_or(internal!("pattern元型がない"))?,
                law,
                &self.control,
            )? {
                enclosing.push((
                    law.exprs()[matching].span.0,
                    binder.name.clone(),
                    LexicalOrigin::Pattern {
                        matching,
                        arm,
                        binder,
                    },
                ));
            }
        }
        enclosing.sort_by_key(|(start, _, _)| *start);
        self.tick()?;
        let mut result = Vec::new();
        for (_, name, rhs) in enclosing {
            self.tick()?;
            result.push((name, rhs));
            self.tick()?;
        }
        Ok(result)
    }
    pub(crate) fn lexical_rhs(
        &self,
        span: (usize, usize),
        name: &str,
    ) -> Result<Option<usize>, ValidationFailure> {
        if self.name_token(span)? != name {
            return Err(internal!("lexical 名の元使用tokenが違う").into());
        }
        let mut result = None;
        for (actual, rhs) in self.lexical_context(span)? {
            self.tick()?;
            if actual == name
                && let LexicalOrigin::Let(rhs) = rhs
            {
                if result.is_some() {
                    return Err(internal!("lexical binder が一意でない").into());
                }
                result = Some(rhs);
            }
            self.tick()?;
        }
        Ok(result)
    }
    fn projects_lexical_binding(
        &self,
        span: (usize, usize),
        name: &str,
    ) -> Result<bool, ValidationFailure> {
        for (actual, origin) in self.lexical_context(span)? {
            self.tick()?;
            if actual == name {
                return Ok(matches!(
                    origin,
                    LexicalOrigin::Iteration(_) | LexicalOrigin::Pattern { .. }
                ));
            }
        }
        Ok(false)
    }
    fn reused_source_value(
        &self,
        graph: &Graph,
        span: (usize, usize),
        bindings: &[Binding],
    ) -> Result<Option<NodeRef>, ValidationFailure> {
        if let Some(id) = self.indexes.inputs.law().program().expressions.get(&span)
            && let ExprKind::Group(child) = self.indexes.inputs.law().exprs()[*id].kind
        {
            let input = self.actual_evaluation(graph, child, bindings)?;
            return Ok(self.evaluation(graph, input)?.2);
        }
        let Some(name) = self.find_name_token(span)? else {
            return Ok(None);
        };
        if self.projects_lexical_binding(span, name)? {
            return Ok(None);
        }
        if let Some(argument) = self.call_parameter(graph, name)? {
            self.recheck_evaluation(graph, argument)?;
            return Ok(self.evaluation(graph, argument)?.2);
        }
        if let Some(binding) = bindings.iter().find(|binding| binding.name == name) {
            return Ok(Some(binding.value));
        }
        if let Some(input) = self.lexical_argument(graph, span, name, bindings)? {
            return Ok(self.evaluation(graph, input)?.2);
        }
        Ok(None)
    }
    fn chain_field_occurrence(
        &self,
        span: (usize, usize),
    ) -> Result<Option<DottedOccurrence>, ValidationFailure> {
        Ok(self.dotted_prefix(span)?.filter(|&(id, count)| {
            count > 1
                && matches!(&self.indexes.inputs.law().exprs()[id].kind, ExprKind::Dotted(parts) if parts.len() > 2)
        }))
    }
    // 完了済みの元Sourceは、その通常Evaluationが固定した既出producerへ戻る。
    // 別の未挿入Scalarが同じSourceを借りて、別出現の値に成り替わらない。
    fn field_source_producer_matches(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
        source: NodeRef,
        bindings: &[Binding],
    ) -> Result<bool, ValidationFailure> {
        self.tick()?;
        if source.0 >= limit {
            return Err(internal!("fieldの元Sourceが既出でない").into());
        }
        let Some(Payload::Expression {
            parameters,
            bindings: source_bindings,
            ..
        }) = &graph.get(source)?.payload
        else {
            return Err(internal!("field producerの元SourceがExpressionでない").into());
        };
        if !parameters.is_empty() || source_bindings != bindings {
            self.tick()?;
            return Ok(false);
        }
        let context = self.current_context(graph);
        for index in self.context_candidates(graph, limit)? {
            let completed = &graph.nodes[index];
            self.tick()?;
            if graph.context_at(index) == context
                && completed.arguments.first() == Some(&source)
                && let Some(Payload::Evaluation {
                    expression,
                    bindings: actual_bindings,
                    value: Some(producer),
                    ..
                }) = &completed.payload
                && *expression == source
                && actual_bindings == bindings
            {
                // 通常finishの第一辺はSource。LawInstance適用wrapperや
                // parameterを残す族集約を、この元式の実producerと混ぜない。
                self.recheck_evaluation(graph, NodeRef(index))?;
                let original = graph.get(*producer)?;
                self.tick()?;
                if !std::ptr::eq(original, node) {
                    return Ok(false);
                }
            }
            self.tick()?;
        }
        self.tick()?;
        Ok(true)
    }
    // 引数の本数ではなく、Scalar自身の元Law出現からchain fieldを照合する。
    // Source辺を消した値も、原始Factの読取りへ読み替えない。
    fn chain_field_source_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(Scalar, Fact), ValidationFailure> {
        self.tick()?;
        let Rule::Input {
            kind: "law",
            location: Location::Law { span },
        } = &node.rule
        else {
            return Err(internal!("chain field値に元Law出現がない").into());
        };
        let (id, count) = self
            .chain_field_occurrence(*span)?
            .ok_or(internal!("元chain field出現でない"))?;
        let prefixes = self.dotted_prefixes(id)?;
        let [owner, own_source] = node.arguments.as_slice() else {
            return Err(internal!("chain field値の実owner・own Source辺がない").into());
        };
        if owner.0 >= limit
            || own_source.0 >= limit
            || graph.context_at(own_source.0) != self.current_context(graph)
        {
            return Err(internal!("chain fieldのown Source・ownerが既出の実評価でない").into());
        }
        let source = graph.get(*own_source)?;
        let Some(Payload::Expression {
            location: Location::Law { span: actual },
            parameters,
            bindings,
        }) = &source.payload
        else {
            return Err(internal!("chain fieldのown Sourceが元Expressionでない").into());
        };
        if actual != span
            || prefixes[count - 1].0 != *span
            || !parameters.is_empty()
            || source.ty != NodeType::Expression(prefixes[count - 1].1.clone())
            || node.ty != NodeType::Value(prefixes[count - 1].1.clone())
            || source.arguments != self.source_arguments(graph, *span, bindings)?
            || !node.evidence.is_empty()
            || !node.reasons.is_empty()
            || node.judgment.is_some()
        {
            return Err(internal!("chain fieldの元span・型・束縛・metadataが違う").into());
        }
        self.validate_at(graph, source, own_source.0)?;
        if !self.field_source_producer_matches(graph, node, limit, *own_source, bindings)? {
            return Err(internal!("chain fieldの元Sourceは別の実producerで評価済み").into());
        }
        self.validate_at(graph, graph.get(*owner)?, owner.0)?;
        let owner_span = prefixes[count - 2].0;
        let original_owner = self.analyze_source(graph, owner_span, bindings)?;
        if original_owner.known_value.as_ref() != Some(graph.scalar(*owner)?) {
            return Err(internal!("chain fieldの実owner値が元入力と違う").into());
        }
        let mut actual_owner = false;
        for index in self.context_candidates(graph, limit)? {
            let candidate = &graph.nodes[index];
            self.tick()?;
            if graph.context_at(index) == self.current_context(graph)
                && let Some(Payload::Evaluation {
                    expression,
                    bindings: owner_bindings,
                    value,
                    ..
                }) = &candidate.payload
                && *value == Some(*owner)
                && owner_bindings == bindings
                && self.expression_span(graph, *expression)? == owner_span
            {
                if candidate.ty != NodeType::Evaluation(prefixes[count - 2].1.clone()) {
                    return Err(internal!("chain fieldの元owner Evaluation型が違う").into());
                }
                self.recheck_evaluation(graph, NodeRef(index))?;
                actual_owner = true;
                self.tick()?;
                break;
            }
            self.tick()?;
        }
        if !actual_owner {
            return Err(internal!("chain field値に元prefixの実owner Evaluationがない").into());
        }
        let Scalar::Subject {
            snapshot,
            subject,
            entity,
        } = graph.scalar(*owner)?
        else {
            return Err(internal!("chain fieldの実ownerがRefでない").into());
        };
        let ExprKind::Dotted(parts) = &self.indexes.inputs.law().exprs()[id].kind else {
            return Err(internal!("chain fieldの元token列がDottedでない").into());
        };
        let field = self.indexes.field(
            &self.state,
            snapshot,
            subject,
            &format!("{entity}.{}", parts[count - 1].name),
        )?;
        let Slot::Known { atom, .. } = &field.slot else {
            return Err(internal!("chain fieldの既知値が欠測slotを指す").into());
        };
        let expected = self
            .indexes
            .observed_scalar(field, &self.control)?
            .ok_or(internal!("chain fieldの元slotに対応する値がない"))?;
        let fact = Fact::from(archsig_input::archmap::FactData {
            snapshot: snapshot.clone(),
            subject: subject.clone(),
            field: Some(field.name.clone()),
            atom: Some(atom.clone()),
        });
        let expected = self
            .object_field_value(&fact)?
            .map(|(v, _)| v)
            .unwrap_or(expected);
        let analysis = self.resolve_analysis(
            graph,
            self.analyze_source(graph, *span, bindings)?,
            &node.arguments,
        )?;
        if field.ty.erase() != prefixes[count - 1].1
            || !matches!(node.scalar_payload(), Some(value) if value == &expected)
            || analysis.known_value.as_ref() != Some(&expected)
            || analysis.scalar_scope.as_ref() != Some(&node.scope)
            || !node.support.matches_flat(&[fact.clone()], &self.control)?
        {
            return Err(internal!("chain field値の元slot・型・支持・Scopeが違う").into());
        }
        self.tick()?;
        Ok((expected, fact))
    }
    // 全Contextの原始field Scalarを、元Sourceと実owner評価へ結ぶ。
    fn call_field_source(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(), ValidationFailure> {
        let Some(value) = node.scalar_payload() else {
            return Err(internal!("field値がScalarでない").into());
        };
        if node.arguments.len() != 1 {
            return Err(internal!("field owner数が違う").into());
        }
        let object_facts;
        let (input_snapshot, pointer) = if let Rule::Input {
            kind: "atom",
            location: Location::ArchMap { pointer, .. },
        } = &node.rule
        {
            let Scalar::Subject { snapshot, .. } = graph.scalar(node.arguments[0])? else {
                return Err(internal!("fieldの実ownerがRefでない").into());
            };
            (snapshot.as_str(), pointer.as_str())
        } else if node.rule == Rule::Construction("object_field") {
            object_facts = node.support.materialize(&self.control)?;
            let fact = object_facts
                .first()
                .ok_or(internal!("対象fieldの元Atomがない"))?;
            let field = self.indexes.field(
                &self.state,
                &fact.snapshot,
                &fact.subject,
                fact.field
                    .as_deref()
                    .ok_or(internal!("対象fieldの元位置がない"))?,
            )?;
            let Slot::Known { pointer, .. } = &field.slot else {
                return Err(internal!("対象fieldの元Atomがない").into());
            };
            (fact.snapshot.as_str(), pointer.as_str())
        } else {
            return Err(internal!("fieldの原始値に元Atom位置がない").into());
        };
        let input_fact = self
            .indexes
            .atoms
            .get(&(input_snapshot, pointer))
            .ok_or(internal!("fieldの元Atom位置がない"))?;
        let input_field = input_fact
            .field
            .as_ref()
            .ok_or(internal!("fieldの元Atomにfieldがない"))?;
        let input_owner = self
            .indexes
            .subject(&input_fact.snapshot, &input_fact.subject)?;
        for source_index in self.context_candidates(graph, limit)? {
            let source = &graph.nodes[source_index];
            self.tick()?;
            if graph.context_at(source_index) != self.current_context(graph) {
                continue;
            }
            let Some(Payload::Expression {
                location: Location::Law { span },
                bindings,
                ..
            }) = &source.payload
            else {
                continue;
            };
            let prefix = self.dotted_prefix(*span)?;
            let Some(id) = self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(span)
                .copied()
                .or(prefix.map(|(id, _)| id))
            else {
                continue;
            };
            let chained = prefix.is_some_and(|(original, count)| {
                count > 1
                    && matches!(&self.indexes.inputs.law().exprs()[original].kind, ExprKind::Dotted(parts) if parts.len() > 2)
            });
            if chained {
                continue;
            }
            let (owner_span, field_name) = match &self.indexes.inputs.law().exprs()[id].kind {
                ExprKind::Dotted(parts) if prefix.is_some_and(|(_, count)| count > 1) => {
                    let count = prefix.ok_or(internal!("callee fieldの元prefixがない"))?.1;
                    (
                        (parts[0].span.0, parts[count - 2].span.1),
                        parts[count - 1].name.as_str(),
                    )
                }
                ExprKind::Field { base, name } => (
                    self.indexes.inputs.law().exprs()[*base].span,
                    name.name.as_str(),
                ),
                _ => continue,
            };
            // 提示supportではなく、元pointerの不変Factとchecked tokenで絞る。
            // 実owner・値・Scopeの照合は、この候補選別の後にも全て行う。
            if format!("{}.{field_name}", input_owner.ty) != *input_field {
                continue;
            }
            if !self.field_source_producer_matches(
                graph,
                node,
                limit,
                NodeRef(source_index),
                bindings,
            )? {
                continue;
            }
            let analysis = self.resolve_analysis(
                graph,
                self.analyze_source(graph, *span, bindings)?,
                &node.arguments,
            )?;
            if analysis.known_value.as_ref() != Some(value)
                || analysis.scalar_scope.as_ref() != Some(&node.scope)
            {
                continue;
            }
            for index in self.context_candidates(graph, limit)? {
                let candidate = &graph.nodes[index];
                self.tick()?;
                if graph.context_at(index) != self.current_context(graph) {
                    continue;
                }
                let Some(Payload::Evaluation {
                    expression,
                    bindings: owner_bindings,
                    value: actual,
                    ..
                }) = &candidate.payload
                else {
                    continue;
                };
                if *actual != Some(node.arguments[0])
                    || self.expression_span(graph, *expression)? != owner_span
                    || owner_bindings != bindings
                {
                    continue;
                }
                self.validate_at(graph, source, source_index)?;
                self.recheck_evaluation(graph, NodeRef(index))?;
                // 候補の元owner出現と実Evaluationを確定してから、そのfieldを引く。
                // 他entityの候補field名を現在ownerへ付けて検索しない。
                let Scalar::Subject {
                    snapshot,
                    subject,
                    entity,
                } = graph.scalar(node.arguments[0])?
                else {
                    return Err(internal!("callee fieldの実ownerがRefでない").into());
                };
                let field = self.indexes.field(
                    &self.state,
                    snapshot,
                    subject,
                    &format!("{entity}.{field_name}"),
                )?;
                let Slot::Known { pointer, atom, .. } = &field.slot else {
                    continue;
                };
                let expected = Fact::from(archsig_input::archmap::FactData {
                    snapshot: snapshot.clone(),
                    subject: subject.clone(),
                    field: Some(field.name.clone()),
                    atom: Some(atom.clone()),
                });
                if !(matches!(&node.rule, Rule::Input {kind: "atom", location: Location::ArchMap {pointer: actual, ..}} if actual == pointer)
                    || node.rule == Rule::Construction("object_field"))
                    || !node.support.matches_flat(&[expected], &self.control)?
                {
                    continue;
                }

                return Ok(());
            }
        }
        Err(internal!("callee field Scalarに同frameの元field・実owner評価がない").into())
    }
    fn call_parts(
        &self,
        graph: &Graph,
        span: (usize, usize),
        children: &[NodeRef],
        limit: usize,
    ) -> Result<(NodeRef, SourceAnalysis, Option<NodeRef>), ValidationFailure> {
        let id = *self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(&span)
            .ok_or(internal!("call元ASTがない"))?;
        let declaration = self
            .named_view(id)?
            .ok_or(internal!("call静的targetがない"))?;
        let archsig_input::law::model::Signature::View { body, params, .. } =
            &declaration.signature
        else {
            unreachable!()
        };
        if children.len() != params.len() + 1 {
            return Err(internal!("call子Evaluation数が元署名と違う").into());
        }
        for child in children {
            if child.0 >= limit {
                return Err(internal!("call子Evaluationが既出でない").into());
            }
        }
        let body_ref = *children.last().ok_or(internal!("call bodyがない"))?;
        let context = graph.context_at(body_ref.0);
        let frame = graph
            .frames
            .get(context.frame.ok_or(internal!("callee bodyのframeがない"))?)
            .ok_or(internal!("callee frameがない"))?;
        if frame.caller != self.current_context(graph)
            || frame.arguments != children[..params.len()]
            || self.expression_span(graph, frame.source)? != span
            || frame.source.0 >= limit
        {
            return Err(internal!("call子と元call frameが違う").into());
        }
        self.frame_arguments(graph, context.frame.unwrap())?;
        self.recheck_evaluation(graph, body_ref)?;
        let (body_source, _, value) = self.evaluation(graph, body_ref)?;
        self.source_matches(graph, body_source, *body)?;
        if graph.context_at(body_source.0) != context {
            return Err(internal!("callee body Sourceのframeが違う").into());
        }
        let bindings = self.expression_bindings(graph, frame.source)?;
        let analysis =
            self.resolve_analysis(graph, self.analyze_source(graph, span, bindings)?, children)?;
        let failed = self
            .owned_call_inputs(graph, frame.source, children, limit)?
            .is_some_and(|(checks, _support)| checks.failure.is_some() || checks.blocked);
        let value = if failed { None } else { value };
        if value.map(|r| graph.scalar(r)).transpose()? != analysis.known_value.as_ref() {
            return Err(internal!("call body値が元入力展開と違う").into());
        }
        Ok((frame.source, analysis, value))
    }
    fn call_source_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<SourceAnalysis, ValidationFailure> {
        let Rule::Input {
            kind: "law",
            location: Location::Law { span },
        } = &node.rule
        else {
            return Err(internal!("call Scalar元規則が違う").into());
        };
        let (_, analysis, _) = self.call_parts(graph, *span, &node.arguments, limit)?;
        if !matches!(node.scalar_payload(), Some(value) if analysis.known_value.as_ref() == Some(value))
            || !node.support.same_facts(&analysis.support, &self.control)?
            || analysis.scalar_scope.as_ref() != Some(&node.scope)
        {
            return Err(internal!("call Scalarが元call値・支持・Scopeと違う").into());
        }
        Ok(analysis)
    }
    fn validate_call_evaluation(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<bool, ValidationFailure> {
        let Some(Payload::Evaluation {
            expression,
            bindings,
            parts,
            value,
            applicability,
            ..
        }) = &node.payload
        else {
            return Ok(false);
        };
        let span = self.expression_span(graph, *expression)?;
        let Some(&id) = self.indexes.inputs.law().program().expressions.get(&span) else {
            return Ok(false);
        };
        if self.named_view(id)?.is_none() {
            return Ok(false);
        }
        if parts.len() == 1
            && self.validate_failed_owned_call(
                graph,
                node,
                *expression,
                &parts[0].children,
                limit,
            )?
        {
            return Ok(true);
        }
        if node.ty
            != NodeType::Evaluation(
                self.indexes
                    .inputs
                    .law()
                    .expr_type(id)
                    .ok_or(internal!("内包元型がない"))?
                    .clone(),
            )
            || parts.len() != 1
            || parts[0].location != (Location::Law { span })
            || parts[0].residual.is_some()
            || parts[0].value != *value
            || *applicability != "applicable"
            || bindings != self.expression_bindings(graph, *expression)?
            || graph.context_at(expression.0) != self.current_context(graph)
        {
            return Err(internal!("call Evaluationの元Source・partが違う").into());
        }
        let (source, analysis, body_value) =
            self.call_parts(graph, span, &parts[0].children, limit)?;
        self.evaluation_missing_reasons(
            graph,
            node,
            *expression,
            &parts[0].children,
            analysis.missing.as_ref(),
        )?;
        if source != *expression
            || !node.support.same_facts(&analysis.support, &self.control)?
            || node.scope != analysis.scope
            || !graph.get(source)?.scope.source_compatible(&analysis.scope)
        {
            return Err(internal!("call Evaluationの元出現・支持・Scopeが違う").into());
        }
        match (*value, body_value) {
            (Some(result), Some(body)) if graph.scalar(result)? == graph.scalar(body)? => {
                if result.0 >= limit || graph.context_at(result.0) != self.current_context(graph) {
                    return Err(internal!("call値のframeが違う").into());
                }
                self.validate_at(graph, graph.get(result)?, result.0)?;
                if graph.get(result)?.arguments != parts[0].children {
                    return Err(internal!("call値の元子Evaluationが違う").into());
                }
            }
            (None, None) => {}
            _ => return Err(internal!("call値がcallee bodyの既知性と違う").into()),
        }
        let expected: Vec<_> = std::iter::once(*expression)
            .chain(parts[0].children.iter().copied())
            .chain(*value)
            .collect();
        if node.arguments != expected {
            return Err(internal!("call Evaluationの導出辺が違う").into());
        }
        Ok(true)
    }
    /// 名前tokenを解釈し直さず、静的検査で確定した参照出現を読む。
    pub(crate) fn named_view(
        &self,
        id: usize,
    ) -> Result<Option<&'a archsig_input::law::model::Declaration>, ValidationFailure> {
        let law = self.indexes.inputs.law();
        let ExprKind::Call { callee, .. } = &law.program().nodes[id].kind else {
            return Ok(None);
        };
        let Some(archsig_input::law::ir::Callee::View(target)) = law.program().callees.get(callee)
        else {
            return Ok(None);
        };
        let declaration = law
            .declarations()
            .get(target)
            .ok_or(internal!("calleeの静的解決先がない"))?;
        let archsig_input::law::model::Signature::View {
            params, returns, ..
        } = &declaration.signature
        else {
            unreachable!()
        };
        // 実containerとMapの所属条件を検査する。Term内の参照は型検査で拒否する。
        let mut pending = Vec::new();
        for ty in std::iter::once(returns).chain(params.iter().map(|p| &p.ty)) {
            self.tick()?;
            pending.push((ty, true));
        }
        while let Some((ty, allowed)) = pending.pop() {
            self.tick()?;
            match ty {
                Type::Owned(_, _) if !allowed => {
                    return Err(ValidationFailure::UnsupportedExpression {
                        location: Location::Law {
                            span: law.program().nodes[id].span,
                        },
                        feature: "Term内部のowner制約を持つview呼出し".into(),
                    });
                }
                Type::Tuple(items) => {
                    for item in items {
                        self.tick()?;
                        pending.push((item, allowed));
                    }
                }
                Type::List(item) | Type::Set(item) | Type::Option(item) => {
                    pending.push((item, allowed))
                }
                Type::Map(from, to) => {
                    pending.push((from, allowed));
                    pending.push((to, allowed));
                }
                Type::Term(params, returns) => {
                    pending.push((returns, false));
                    for parameter in params {
                        self.tick()?;
                        pending.push((parameter, false));
                    }
                }
                _ => {}
            }
            self.tick()?;
        }
        Ok(Some(declaration))
    }
    fn frame_arguments(
        &self,
        graph: &Graph,
        index: usize,
    ) -> Result<FrameInputs, ValidationFailure> {
        self.validation_graph_session(graph, || {
            self.tick()?;
            let frame = graph
                .frames
                .get(index)
                .ok_or(internal!("call frameがない"))?;
            let limit = self.state.cutoff.get().min(graph.nodes.len());
            let prefix = std::iter::once(frame.source)
                .chain(frame.arguments.iter().copied())
                .map(|r| r.0)
                .max()
                .ok_or(internal!("callの元producerがない"))?;
            if prefix >= limit {
                return Err(internal!("call frameに未出producerがある").into());
            }
            // 実引数はframe作成より前の不変prefixだけで復元する。
            // 後から生成した別call/Domainを根拠にもcache keyにも混ぜない。
            let prefix = prefix + 1;
            let old_limit = self.state.cutoff.scoped(prefix);
            let scoped = self
                .state
                .universal_context
                .borrow()
                .clone()
                .map(|mut scoped| {
                    scoped
                        .calls
                        .retain(|call| call.callee.frame.is_some_and(|i| i < index));
                    scoped
                        .local_axes
                        .retain(|axis| axis.domain.is_none_or(|r| r.0 < prefix));
                    scoped
                });
            let previous = self.state.universal_context.scoped(scoped);
            let result = self.frame_arguments_inner(graph, index);
            previous.restore();
            old_limit.restore();
            result
        })
    }
    fn frame_arguments_inner(
        &self,
        graph: &Graph,
        index: usize,
    ) -> Result<FrameInputs, ValidationFailure> {
        self.tick()?;
        if let Some(value) = self.universal_completion_frame(graph, index)? {
            return Ok(value);
        }
        let cache_key = (index, self.state.cutoff.get().min(graph.nodes.len()));
        let universal = self.state.universal_context.borrow().clone();
        if let Some(active) = &universal {
            let cached = self
                .results
                .cache
                .borrow()
                .universal_frames
                .iter()
                .find(|(i, l, a, _)| *i == index && *l == cache_key.1 && a == active)
                .map(|entry| entry.3.clone());
            if let Some(value) = cached {
                self.tick()?;
                return Ok(value);
            }
        }
        if universal.is_none()
            && let Some(value) = self.results.cache.borrow().frames.get(&cache_key).cloned()
        {
            return Ok(value);
        }
        let frame = graph
            .frames
            .get(index)
            .ok_or(internal!("call frameがない"))?;
        if frame.caller.frame.is_some_and(|parent| parent >= index) {
            return Err(internal!("call frameの親が先行しない").into());
        }
        if graph.context_at(frame.source.0) != frame.caller {
            return Err(internal!("call Sourceがcaller frameと違う").into());
        }
        let span = self.expression_span(graph, frame.source)?;
        let id = *self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(&span)
            .ok_or(internal!("call frameの元ASTがない"))?;
        let d = self
            .named_view(id)?
            .ok_or(internal!("call frameがnamed viewでない"))?;
        let archsig_input::law::model::Signature::View { params, .. } = &d.signature else {
            unreachable!()
        };
        let ExprKind::Call { args, .. } = &self.indexes.inputs.law().exprs()[id].kind else {
            unreachable!()
        };
        if args.len() != frame.arguments.len() || params.len() != args.len() {
            return Err(internal!("call引数数が元署名と違う").into());
        }
        let previous = self.state.context.scoped(Some(frame.caller));
        let result = (|| {
            self.validate_at(graph, graph.get(frame.source)?, frame.source.0)?;
            let mut bindings = Vec::new();
            let mut variables = BTreeMap::new();
            let mut base = graph.get(frame.source)?.scope.clone();
            base.readings.insert(d.reading.clone());
            for ((parameter, &arg), &reference) in params.iter().zip(args).zip(&frame.arguments) {
                self.tick()?;
                if reference.0 <= frame.source.0 || graph.context_at(reference.0) != frame.caller {
                    return Err(internal!("call実引数が元callerの既出評価でない").into());
                }
                self.recheck_evaluation(graph, reference)?;
                let (expression, actual, value) = self.evaluation(graph, reference)?;
                self.source_matches(graph, expression, arg)?;
                if graph.context_at(expression.0) != frame.caller {
                    return Err(internal!("実引数Sourceのframeが違う").into());
                }
                let mut analysis = self.analyze_source(
                    graph,
                    self.indexes.inputs.law().exprs()[arg].span,
                    actual,
                )?;
                analysis
                    .scope
                    .merge_quantifiers(&graph.get(reference)?.scope);
                if let Some(scope) = &mut analysis.scalar_scope
                    && let Some(value) = value
                {
                    scope.merge_quantifiers(&graph.get(value)?.scope);
                }
                if value.map(|r| graph.scalar(r)).transpose()? != analysis.known_value.as_ref() {
                    return Err(internal!("call実引数が元入力の値と違う").into());
                }
                if let Some(value) = value {
                    bindings.push(Binding {
                        name: parameter.name.clone(),
                        ty: parameter.ty.erase(),
                        value,
                    });
                }
                variables.insert(
                    parameter.name.clone(),
                    SourceValue {
                        condition_failed: graph
                            .get(reference)?
                            .reasons
                            .iter()
                            .any(|r| matches!(r.kind, ReasonKind::ConditionFailed { .. })),
                        condition_pending: analysis.condition_pending,
                        symbolic: analysis.symbolic,
                        comparison: analysis.comparison,
                        affine: analysis.affine,
                        scope: analysis.scope,
                        known_value: analysis.known_value,
                        support: analysis.support,
                        scalar_scope: analysis.scalar_scope,
                    },
                );
            }
            for variable in variables.values_mut() {
                variable.scope.merge(&base);
            }
            Ok((bindings, variables, base))
        })();
        previous.restore();
        if let Ok(value) = &result {
            if let Some(active) = universal {
                self.results.cache.borrow_mut().universal_frames.push((
                    index,
                    cache_key.1,
                    active,
                    value.clone(),
                ));
            } else {
                self.results
                    .cache
                    .borrow_mut()
                    .frames
                    .insert(cache_key, value.clone());
            }
        }
        result
    }
    fn comprehension_parts(
        &self,
        graph: &Graph,
        span: (usize, usize),
        children: &[NodeRef],
        limit: usize,
    ) -> Result<(NodeRef, SourceAnalysis), ValidationFailure> {
        let id = *self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(&span)
            .ok_or(internal!("内包元ASTがない"))?;
        let ExprKind::Comprehension {
            elem,
            domain,
            filter,
            ..
        } = self.indexes.inputs.law().exprs()[id].kind
        else {
            return Err(internal!("内包元式が違う").into());
        };
        let input = *children.first().ok_or(internal!("内包domain子がない"))?;
        if children.iter().any(|child| child.0 >= limit)
            || graph.context_at(input.0) != self.current_context(graph)
        {
            return Err(internal!("内包子の既出性/親Contextが違う").into());
        }
        self.recheck_evaluation(graph, input)?;
        let (domain_source, bindings, value) = self.evaluation(graph, input)?;
        self.source_matches(graph, domain_source, domain)?;
        let mut own = None;
        for index in self.context_candidates(graph, limit)? {
            let node = &graph.nodes[index];
            self.tick()?;
            if graph.context_at(index) == self.current_context(graph)
                && matches!(&node.payload,Some(Payload::Expression {location:Location::Law {span:actual},bindings:actual_bindings,..}) if *actual==span && actual_bindings==bindings)
            {
                self.validate_at(graph, node, index)?;
                own = Some(NodeRef(index));
                break;
            }
        }
        let own = own.ok_or(internal!("内包値の既出own Sourceがない"))?;
        let analysis =
            self.resolve_analysis(graph, self.analyze_source(graph, span, bindings)?, children)?;
        let output = self
            .indexes
            .inputs
            .law()
            .expr_type(id)
            .ok_or(internal!("内包型がない"))?;
        let input_value = value.map(|r| graph.scalar(r)).transpose()?;
        let mut cursor = 1;
        let mut seen = Vec::new();
        let mut used_support = vec![graph.get(input)?.support.clone()];
        let mut scope = graph.get(input)?.scope.clone();
        let mut collected = Vec::new();
        let mut known = input_value.is_some();
        if let Some(input_value) = input_value {
            for position in data::comprehension_positions(input_value, output, &self.control)? {
                self.tick()?;
                let first = *children
                    .get(cursor)
                    .ok_or(internal!("内包に反復漏れがある"))?;
                let context = graph.context_at(first.0);
                let index = context
                    .iteration
                    .ok_or(internal!("内包子に反復Contextがない"))?;
                let record = graph
                    .iterations
                    .get(index)
                    .ok_or(internal!("内包反復元がない"))?;
                if record.caller != self.current_context(graph)
                    || record.source != own
                    || record.domain != input
                    || context.frame != record.caller.frame
                    || context.case != record.caller.case
                    || context.instance != record.caller.instance
                    || context.request != record.caller.request
                {
                    return Err(internal!("内包子の元Source/domain/親Contextが違う").into());
                }
                let inputs = self.iteration_input(graph, index)?;
                match (&record.member, input_value) {
                    (super::call::Member::ListPosition(actual), Scalar::List { .. })
                        if *actual == position => {}
                    (super::call::Member::SetElement(_), Scalar::Set { items, .. })
                        if matches!(output, Type::List(_)) =>
                    {
                        if !data::equal(&items[position], &inputs.1, &self.control)? {
                            return Err(internal!("List内包のSet要素が正規順と違う").into());
                        }
                    }
                    (super::call::Member::SetElement(_), Scalar::Set { .. })
                        if !data::contains(&seen, &inputs.1, &self.control)? =>
                    {
                        seen.push(inputs.1.clone());
                    }
                    _ => {
                        return Err(
                            internal!("内包走査のList位置/Set要素が重複または不一致").into()
                        );
                    }
                }
                let mut consume = |expected: usize| -> Result<Option<NodeRef>, ValidationFailure> {
                    let reference = *children
                        .get(cursor)
                        .ok_or(internal!("内包の必要子がない"))?;
                    cursor += 1;
                    if graph.context_at(reference.0) != context {
                        return Err(internal!("内包子が別反復に属する").into());
                    }
                    self.recheck_evaluation(graph, reference)?;
                    let (source, actual, value) = self.evaluation(graph, reference)?;
                    self.source_matches(graph, source, expected)?;
                    if actual != bindings {
                        return Err(internal!("内包子の宣言束縛が違う").into());
                    }
                    used_support.push(graph.get(reference)?.support.clone());
                    scope.merge(&graph.get(reference)?.scope);
                    Ok(value)
                };
                let condition = if let Some(filter) = filter {
                    match consume(filter)?.map(|r| graph.scalar(r)).transpose()? {
                        Some(Scalar::Bool(value)) => Some(*value),
                        None => None,
                        _ => return Err(internal!("内包filter実値がBoolでない").into()),
                    }
                } else {
                    Some(true)
                };
                match condition {
                    Some(true) => {
                        if let Some(value) = consume(elem)? {
                            collected.push(graph.scalar(value)?.clone());
                        } else {
                            known = false;
                        }
                    }
                    Some(false) => {}
                    None => known = false,
                }
            }
        }
        if cursor != children.len() {
            return Err(internal!("内包に余分な反復/除外elemがある").into());
        }
        let used_support = Support::sum(vec![], used_support);
        let computed = if known {
            Some(data::comprehension_value(output, collected, &self.control)?)
        } else {
            None
        };
        if computed != analysis.known_value
            || scope != analysis.scope
            || !used_support.same_facts(&analysis.support, &self.control)?
        {
            return Err(internal!("内包の元domain/filter/採用値・支持・範囲が違う").into());
        }
        Ok((own, analysis))
    }
    fn comprehension_source_analysis(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<SourceAnalysis, ValidationFailure> {
        let Rule::Input {
            kind: "law",
            location: Location::Law { span },
        } = &node.rule
        else {
            return Err(internal!("内包Scalarの元規則がない").into());
        };
        let (_, analysis) = self.comprehension_parts(graph, *span, &node.arguments, limit)?;
        if !matches!(node.scalar_payload(),Some(value) if analysis.known_value.as_ref()==Some(value))
            || !node.support.same_facts(&analysis.support, &self.control)?
            || analysis.scalar_scope.as_ref() != Some(&node.scope)
        {
            return Err(internal!("内包Scalarが元入力/値/支持/Scopeと違う").into());
        }
        Ok(analysis)
    }
    fn validate_comprehension_evaluation(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<bool, ValidationFailure> {
        let Some(Payload::Evaluation {
            expression,
            bindings,
            parts,
            value,
            applicability,
            ..
        }) = &node.payload
        else {
            return Ok(false);
        };
        let span = self.expression_span(graph, *expression)?;
        let Some(&id) = self.indexes.inputs.law().program().expressions.get(&span) else {
            return Ok(false);
        };
        if !matches!(
            self.indexes.inputs.law().exprs()[id].kind,
            ExprKind::Comprehension { .. }
        ) {
            return Ok(false);
        }
        if parts.len() != 1
            || parts[0].location != (Location::Law { span })
            || parts[0].value != *value
            || parts[0].residual.is_some()
            || *applicability != "applicable"
            || graph.context_at(expression.0) != self.current_context(graph)
        {
            return Err(internal!("内包Evaluationの元出現/型/partが違う").into());
        }
        let (own, analysis) = self.comprehension_parts(graph, span, &parts[0].children, limit)?;
        if own != *expression
            || self.expression_bindings(graph, own)? != bindings
            || node.scope != analysis.scope
            || !node.support.same_facts(&analysis.support, &self.control)?
        {
            return Err(internal!("内包Evaluationが元Source/支持/Scopeと違う").into());
        }
        let arguments: Vec<_> = std::iter::once(*expression)
            .chain(parts[0].children.iter().copied())
            .chain(*value)
            .collect();
        if node.arguments != arguments {
            return Err(internal!("内包Evaluationの構成辺が違う").into());
        }
        let mut reasons = Vec::new();
        for child in &parts[0].children {
            self.tick()?;
            reasons.extend(graph.get(*child)?.reasons.iter().cloned());
        }
        sort_reasons(&mut reasons);
        if node.reasons.len() != reasons.len() {
            return Err(internal!("内包Evaluationの元欠測理由数が違う").into());
        }
        for (actual, expected) in node.reasons.iter().zip(&reasons) {
            self.tick()?;
            // canonical理由の既存dedupと同じ、全wire欄の同一性を照合する。
            if actual.wire() != expected.wire() {
                return Err(internal!("内包Evaluationの元欠測理由が違う").into());
            }
        }
        match (value, &analysis.known_value) {
            (Some(value), Some(expected)) => {
                let scalar = graph.get(*value)?;
                if graph.context_at(value.0) != self.current_context(graph)
                    || graph.scalar(*value)? != expected
                    || scalar.arguments != parts[0].children
                    || !matches!(&scalar.rule,Rule::Input {kind:"law",location:Location::Law {span:actual}} if *actual==span)
                {
                    return Err(internal!("内包の生成値の元出現/反復辺が違う").into());
                }
                self.validate_at(graph, scalar, value.0)?;
            }
            (None, None) => {}
            _ => return Err(internal!("未知の内包を通常値へ変えている").into()),
        }
        Ok(true)
    }
    fn iteration_for(
        &self,
        graph: &Graph,
        comp: usize,
    ) -> Result<Option<usize>, ValidationFailure> {
        let mut current = self.current_context(graph).iteration;
        while let Some(index) = current {
            self.tick()?;
            let record = graph
                .iterations
                .get(index)
                .ok_or(internal!("反復索引がない"))?;
            if self.expression_span(graph, record.source)?
                == self.indexes.inputs.law().exprs()[comp].span
            {
                return Ok(Some(index));
            }
            if record
                .caller
                .iteration
                .is_some_and(|parent| parent >= index)
            {
                return Err(internal!("反復の親が先行しない").into());
            }
            current = record.caller.iteration;
        }
        Ok(None)
    }
    fn iteration_input(
        &self,
        graph: &Graph,
        index: usize,
    ) -> Result<IterationInputs, ValidationFailure> {
        self.tick()?;
        let record = graph
            .iterations
            .get(index)
            .ok_or(internal!("反復元がない"))?;
        if matches!(graph.get(record.source)?.rule, Rule::OrdinarySource(_)) {
            let (input, producer, scope) = self.ordinary_iteration_input(
                graph,
                index,
                self.state.cutoff.get().min(graph.nodes.len()),
            )?;
            let previous = self.state.context.scoped(Some(record.caller));
            let verified = (|| {
                for reference in [
                    record.source,
                    input,
                    record.finite.ok_or(internal!("In Domain無し"))?,
                    producer,
                ] {
                    self.validate_at(graph, graph.get(reference)?, reference.0)?;
                }
                Ok::<_, ValidationFailure>(())
            })();
            previous.restore();
            verified?;
            return Ok(std::rc::Rc::new((
                input,
                graph.scalar(producer)?.clone(),
                IterationAnalysis {
                    scope,
                    support: graph.get(input)?.support.clone(),
                },
            )));
        }

        let mut cache_key =
            IterationKey::Cutoff(index, self.state.cutoff.get().min(graph.nodes.len()));
        let typed_environment = self.state.validation_graph.get() == Some(graph as *const Graph)
            && graph
                .iterations
                .get(index)
                .is_some_and(|record| record.caller.case.is_none())
            && self.can_borrow_domain()
            && self.indexes.affine_valuation.is_empty()
            && self.indexes.primitive_input_valuation.is_none()
            && self.state.evaluation_capture.borrow().is_none();
        if !typed_environment
            && let Some(value) = self
                .results
                .cache
                .borrow()
                .iterations
                .get(&cache_key)
                .cloned()
        {
            return Ok(value);
        }
        let record = graph
            .iterations
            .get(index)
            .ok_or(internal!("反復元がない"))?;
        if record
            .caller
            .iteration
            .is_some_and(|parent| parent >= index)
            || record.source.0 >= record.domain.0
            || record.domain.0 >= self.state.cutoff.get().min(graph.nodes.len())
        {
            return Err(internal!("反復元Source/domain/親の先行性が違う").into());
        }
        if graph.context_at(record.source.0) != record.caller
            || graph.context_at(record.domain.0) != record.caller
        {
            return Err(internal!("反復元が親Contextに属さない").into());
        }
        let span = self.expression_span(graph, record.source)?;
        let id = *self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(&span)
            .ok_or(internal!("反復元ASTがない"))?;
        let (domain, _) = self.iteration_syntax(id)?;
        // 先行性・親Context・元ASTはcallごとに確認済み。immutable Graphの同じ
        // 検査epochで、動的環境も読取り収集もない型枝の成功だけを再利用する。
        // source/Domainの成功checkedとこのmemoはclear_validationで同時失効する。
        // 型枝の値・Scope・支持は固定Law、record、照合済みDomainだけから決まり、
        // caller cutoffは上の先行性検査にだけ残る。collectionの分析は共有しない。
        if typed_environment {
            if domain.is_none() {
                cache_key = IterationKey::Typed { graph, index };
            }
            if let Some(value) = self
                .results
                .cache
                .borrow()
                .iterations
                .get(&cache_key)
                .cloned()
            {
                return Ok(value);
            }
        }
        let previous = self.state.context.scoped(Some(record.caller));
        let result = (|| {
            self.validate_at(graph, graph.get(record.source)?, record.source.0)?;
            if domain.is_none() {
                let finite = record.finite.ok_or(internal!("型量化反復にDomainがない"))?;
                if record.domain != finite {
                    return Err(internal!("型量化の元域が型Domainでない").into());
                }
                self.validate_at(graph, graph.get(finite)?, finite.0)?;
                let node = graph.get(finite)?;
                if node.arguments.first() != Some(&record.source) {
                    return Err(internal!("型量化Domainの元Sourceが違う").into());
                }
                let Some(Payload::Domain { ty, elements }) = &node.payload else {
                    return Err(internal!("型量化の有限域がない").into());
                };
                let super::call::Member::SetElement(member) = &record.member else {
                    return Err(internal!("型量化binderが要素でない").into());
                };
                if member.ty() != *ty
                    || !elements
                        .iter()
                        .any(|r| graph.scalar(*r).is_ok_and(|value| value == member))
                {
                    return Err(internal!("型量化binderが実型域に属さない").into());
                }
                let spec = quantifier::spec(self.indexes.inputs.law(), id, &self.control)?;
                let mut scope = node.scope.clone();
                scope.add_quantifier(spec.descriptor(Some(finite), Some(record.caller)));
                return Ok((
                    finite,
                    member.clone(),
                    IterationAnalysis {
                        scope: scope.clone(),
                        support: node.support.clone(),
                    },
                ));
            }
            let domain = domain.ok_or(internal!("反復元collectionASTがない"))?;
            self.recheck_evaluation(graph, record.domain)?;
            let (source, bindings, value) = self.evaluation(graph, record.domain)?;
            self.source_matches(graph, source, domain)?;
            if self.expression_bindings(graph, record.source)? != bindings {
                return Err(internal!("反復元の実束縛が違う").into());
            }
            let mut analysis = self.analyze_source(
                graph,
                self.indexes.inputs.law().exprs()[domain].span,
                bindings,
            )?;
            if value.map(|r| graph.scalar(r)).transpose()? != analysis.known_value.as_ref() {
                return Err(internal!("反復域値が元入力と違う").into());
            }
            analysis
                .scope
                .merge_quantifiers(&graph.get(record.domain)?.scope);
            let value = graph.scalar(value.ok_or(internal!("未知domainに反復がある"))?)?;
            let quantified = matches!(
                self.indexes.inputs.law().exprs()[id].kind,
                ExprKind::Quant { .. }
            );
            if quantified {
                let finite = record.finite.ok_or(internal!("量化反復にDomainがない"))?;
                self.validate_at(graph, graph.get(finite)?, finite.0)?;
                if graph.get(finite)?.arguments.get(..2)
                    != Some([record.source, record.domain].as_slice())
                {
                    return Err(internal!("量化反復Domainの元辺が違う").into());
                }
                let spec = quantifier::spec(self.indexes.inputs.law(), id, &self.control)?;
                let mut scope = Scope::default();
                scope.add_quantifier(spec.descriptor(Some(finite), Some(record.caller)));
                analysis.scope.merge(&scope);
                analysis
                    .scope
                    .order_quantifiers_like(&graph.get(record.source)?.scope);
            } else if record.finite.is_some() {
                return Err(internal!("内包反復に量化Domainがある").into());
            }
            let member = match (&record.member, value) {
                (
                    super::call::Member::SetElement(member),
                    Scalar::List { element, items } | Scalar::Set { element, items },
                ) if quantified
                    && member.ty() == *element
                    && data::contains(items, member, &self.control)? =>
                {
                    let Some(Payload::Domain { elements, .. }) = &graph
                        .get(record.finite.ok_or(internal!("量化反復にDomainがない"))?)?
                        .payload
                    else {
                        return Err(internal!("量化反復の有限域がない").into());
                    };
                    if !elements
                        .iter()
                        .any(|r| graph.scalar(*r).is_ok_and(|value| value == member))
                    {
                        return Err(internal!("量化binderが実Domain要素でない").into());
                    }
                    member.clone()
                }
                (super::call::Member::ListPosition(position), Scalar::List { items, .. })
                    if !quantified =>
                {
                    items
                        .get(*position)
                        .ok_or(internal!("List反復位置が域外"))?
                        .clone()
                }
                (super::call::Member::SetElement(member), Scalar::Set { element, items })
                    if !quantified
                        && member.ty() == *element
                        && data::contains(items, member, &self.control)? =>
                {
                    member.clone()
                }
                _ => return Err(internal!("List位置/Set要素が元domainと違う").into()),
            };
            Ok((
                record.domain,
                member,
                IterationAnalysis {
                    scope: analysis.scope,
                    support: analysis.support,
                },
            ))
        })();
        let result = result.map(std::rc::Rc::new);
        previous.restore();
        if let Ok(value) = &result {
            self.results
                .cache
                .borrow_mut()
                .iterations
                .insert(cache_key, value.clone());
        }
        result
    }
    fn iteration_binding(
        &self,
        graph: &Graph,
        span: (usize, usize),
        name: &str,
        bindings: &[Binding],
    ) -> Result<Option<(NodeRef, Scalar)>, ValidationFailure> {
        if self.name_token(span)? != name {
            return Err(internal!("反復名の元使用tokenが違う").into());
        }
        let mut result = None;
        for (actual, origin) in self.lexical_context(span)? {
            self.tick()?;
            if actual == name
                && let LexicalOrigin::Iteration(comp) = origin
            {
                let index = self
                    .iteration_for(graph, comp)?
                    .ok_or(internal!("反復binderの実Contextがない"))?;
                let record = &graph.iterations[index];
                if self.expression_bindings(graph, record.source)? != bindings {
                    return Err(internal!("反復binderの宣言束縛が違う").into());
                }
                let inputs = self.iteration_input(graph, index)?;
                let (domain, member) = (inputs.0, inputs.1.clone());
                if result.replace((domain, member)).is_some() {
                    return Err(internal!("反復binderが一意でない").into());
                }
            }
        }
        Ok(result)
    }
    pub(crate) fn iteration_argument(
        &self,
        graph: &Graph,
        span: (usize, usize),
        name: &str,
        bindings: &[Binding],
    ) -> Result<Option<(NodeRef, Scalar)>, ValidationFailure> {
        Ok(self
            .iteration_binding(graph, span, name, bindings)?
            .filter(|(input, _)| {
                matches!(
                    graph.get(*input).map(|n| &n.ty),
                    Ok(NodeType::Evaluation(_))
                )
            }))
    }
    pub(super) fn type_iteration_argument(
        &self,
        graph: &Graph,
        span: (usize, usize),
        name: &str,
        bindings: &[Binding],
    ) -> Result<Option<(NodeRef, Scalar)>, ValidationFailure> {
        Ok(self
            .iteration_binding(graph, span, name, bindings)?
            .filter(|(input, _)| matches!(graph.get(*input).map(|n| &n.ty), Ok(NodeType::Domain))))
    }
    pub(crate) fn source_arguments(
        &self,
        graph: &Graph,
        span: (usize, usize),
        bindings: &[Binding],
    ) -> Result<Vec<NodeRef>, ValidationFailure> {
        self.source_arguments_mode(graph, span, bindings, true)
    }
    fn source_arguments_mode(
        &self,
        graph: &Graph,
        span: (usize, usize),
        bindings: &[Binding],
        legacy_iteration: bool,
    ) -> Result<Vec<NodeRef>, ValidationFailure> {
        let mut arguments: Vec<_> = bindings.iter().map(|b| b.value).collect();
        let context = self.current_context(graph);
        if context.frame.is_none() && context.iteration.is_none() && context.instance.is_none() {
            let request = graph
                .requests
                .get(context.request)
                .ok_or(internal!("Sourceの元Requestがない"))?;
            let Selector::Declaration { name } = &request.head else {
                return Err(internal!("Sourceの元Request headが宣言でない").into());
            };
            let declaration = self
                .indexes
                .inputs
                .law()
                .declarations()
                .get(name)
                .ok_or(internal!("Sourceの元Request宣言がない"))?;
            let params = match &declaration.signature {
                archsig_input::law::model::Signature::View { params, .. }
                | archsig_input::law::model::Signature::Law { params, .. } => params,
                _ => return Err(internal!("Sourceの元署名がない").into()),
            };
            for p in params {
                if let Some(binding) = bindings.iter().find(|b| b.name == p.name)
                    && let Some(check) =
                        self.require_owned_binding(graph, request, p, binding.value)?
                {
                    arguments.push(check);
                }
            }
        }
        if let Some(index) = self.current_context(graph).frame {
            let frame = graph
                .frames
                .get(index)
                .ok_or(internal!("Sourceのcall frameがない"))?;
            arguments.push(frame.source);
            arguments.extend(&frame.arguments);
        }
        if let Some(index) = self
            .current_context(graph)
            .iteration
            .filter(|_| legacy_iteration)
        {
            let record = graph
                .iterations
                .get(index)
                .ok_or(internal!("Sourceの反復がない"))?;
            arguments.extend([record.source, record.domain]);
            if record.finite != Some(record.domain) {
                arguments.extend(record.finite);
            }
            if let Some(domain) = record.finite {
                let inputs = self.iteration_input(graph, index)?;
                let member = &inputs.1;
                let Some(Payload::Domain { elements, .. }) = &graph.get(domain)?.payload else {
                    return Err(internal!("量化SourceのDomain要素がない").into());
                };
                let reference = *elements
                    .iter()
                    .find(|r| graph.scalar(**r).is_ok_and(|v| v == member))
                    .ok_or(internal!("量化Sourceの実memberがない"))?;
                arguments.push(reference);
            }
        }
        if let Some(index) = self.current_context(graph).instance {
            let record = graph
                .instances
                .get(index)
                .ok_or(internal!("Sourceの実instanceがない"))?;
            arguments.extend([record.source, record.domain, record.member]);
        }
        if let Some(case) = self.current_context(graph).case {
            let record = graph
                .cases
                .get(case)
                .ok_or(internal!("Sourceの補完がない"))?;
            arguments.push(record.seed);
            if let super::call::CompletionOrigin::Domain(domain) = record.origin {
                arguments.push(domain);
            }
            arguments.push(record.member);
            arguments.extend(record.values.iter().copied());
        }
        for (matching, arm) in self.enclosing_matches(span)? {
            let ExprKind::Match { scrutinee, .. } =
                self.indexes.inputs.law().exprs()[matching].kind
            else {
                unreachable!()
            };
            let input = self.actual_evaluation(graph, scrutinee, bindings)?;
            let value = self
                .evaluation(graph, input)?
                .2
                .map(|r| graph.scalar(r))
                .transpose()?;
            if self.select_match_arm(
                graph,
                matching,
                bindings,
                value,
                self.evaluation(graph, input)?.0,
            )? != Some(arm)
            {
                return Err(internal!("Sourceが実選択armに属さない").into());
            }
            arguments.push(input);
        }
        // whole族の原式では未束縛ownerを選ばない。各実rowのSourceが
        // 実際のparameter producerをOwned型域へ結び、その由来を再検査する。
        if let Some(&id) = self.indexes.inputs.law().program().expressions.get(&span)
            && matches!(
                self.indexes.inputs.law().exprs()[id].kind,
                ExprKind::Quant { .. }
            )
        {
            let family_template = if context.frame.is_none()
                && context.iteration.is_none()
                && context.instance.is_none()
            {
                self.family_plan(&graph.requests[context.request])?
                    .is_some_and(|plan| {
                        span == self.indexes.inputs.law().exprs()[plan.body].span
                            || Some(span)
                                == plan
                                    .guard
                                    .map(|guard| self.indexes.inputs.law().exprs()[guard].span)
                    })
            } else {
                false
            };
            if !family_template {
                arguments.extend(self.owned_type_arguments(graph, id, bindings)?);
            }
        }
        Ok(arguments)
    }
    pub(crate) fn call_parameter(
        &self,
        graph: &Graph,
        name: &str,
    ) -> Result<Option<NodeRef>, ValidationFailure> {
        let Some(index) = self.current_context(graph).frame else {
            return Ok(None);
        };
        let frame = graph
            .frames
            .get(index)
            .ok_or(internal!("parameterのframeがない"))?;
        let span = self.expression_span(graph, frame.source)?;
        let d = self
            .named_view(
                *self
                    .indexes
                    .inputs
                    .law()
                    .program()
                    .expressions
                    .get(&span)
                    .ok_or(internal!("call ASTがない"))?,
            )?
            .ok_or(internal!("call targetがない"))?;
        let archsig_input::law::model::Signature::View { params, .. } = &d.signature else {
            unreachable!()
        };
        if frame.arguments.len() != params.len() {
            return Err(internal!("call引数数が元署名と違う").into());
        }
        Ok(params
            .iter()
            .position(|p| p.name == name)
            .map(|i| frame.arguments[i]))
    }
    pub(crate) fn analyze_source(
        &self,
        graph: &Graph,
        span: (usize, usize),
        bindings: &[Binding],
    ) -> Result<SourceAnalysis, ValidationFailure> {
        self.validation_graph_session(graph, || {
            self.tick()?;
            // 全域Plan/Domain/実call/補完を全て含む専用keyで同じ不変借用内だけ共有する。
            if self.state.universal_context.borrow().is_some() {
                return self.universal_source_with_context(graph, span, bindings);
            }
            let context = self.current_context(graph);
            let cutoff = self.state.cutoff.get().min(graph.nodes.len());
            let cached = self
                .results
                .cache
                .borrow()
                .sources
                .get(context, cutoff, span, bindings);
            if let Some(value) = cached {
                return Ok(value);
            }
            let previous = self.state.scoped_context.scoped(Some(context));
            let previous_completion = self.state.completion_values.scoped(Vec::new());
            let result = (|| {
                if let Some(case) = context.case {
                    *self.state.completion_values.borrow_mut() =
                        self.completion_values(graph, case)?;
                }
                self.analyze_source_uncached(graph, span, bindings)
            })();
            previous_completion.restore();
            previous.restore();
            let value = result?;
            self.results
                .cache
                .borrow_mut()
                .sources
                .insert(context, (cutoff, span, bindings.to_vec(), value.clone()));
            Ok(value)
        })
    }
    fn analyze_source_uncached(
        &self,
        graph: &Graph,
        span: (usize, usize),
        bindings: &[Binding],
    ) -> Result<SourceAnalysis, ValidationFailure> {
        #[cfg(test)]
        data::observe_actual(span, self.current_context(graph), "source_analysis", 0);
        self.analyze_source_with_guard(graph, span, bindings, None, false)
    }
    fn analyze_source_with_guard(
        &self,
        graph: &Graph,
        span: (usize, usize),
        bindings: &[Binding],
        forms: Option<&mut Option<Vec<super::affine::Form>>>,
        inputs_only: bool,
    ) -> Result<SourceAnalysis, ValidationFailure> {
        #[cfg(any(test, feature = "test-support"))]
        let skip_index = self.control.has_probe();
        #[cfg(not(any(test, feature = "test-support")))]
        let skip_index = false;
        let declaration = if !skip_index {
            self.tick()?;
            self.indexes
                .law_index
                .owning_declaration(span, self.indexes.inputs.law())?
        } else {
            let mut declaration = None;
            for d in self.indexes.inputs.law().declarations().values() {
                self.tick()?;
                if d.span.0 <= span.0 && span.1 <= d.span.1 {
                    if declaration.is_some() {
                        return Err(internal!("原式を所有する宣言が一意でない").into());
                    }
                    declaration = Some(d);
                }
                self.tick()?;
            }
            declaration.ok_or(internal!("原式を所有する宣言がない"))?
        };
        if let Some(index) = self.current_context(graph).instance {
            if !self.native_law_source_allowed(graph, index, span)? {
                if let Some(source) =
                    self.native_law_skipped_source(graph, index, span, bindings)?
                {
                    return Ok(source);
                }
                return Err(internal!("未成立guardのnative Law bodyは評価できない").into());
            }
        }
        if let Some(index) = self.current_context(graph).instance {
            if let Some(source) = self.finite_family_skipped_source(graph, index, span, bindings)? {
                return Ok(source);
            }
        }
        if matches!(
            declaration.signature,
            archsig_input::law::model::Signature::Relation { .. }
        ) {
            let index = self
                .current_context(graph)
                .instance
                .ok_or(internal!("元relation instanceがない"))?;
            if !crate::observed::public_compare::relation_sources::source_allowed(
                graph, index, span,
            )? {
                return Err(internal!("未成立guardのrelation bodyは評価できない").into());
            }
        }
        let params = match &declaration.signature {
            archsig_input::law::model::Signature::View { params, .. }
            | archsig_input::law::model::Signature::Law { params, .. } => params,
            archsig_input::law::model::Signature::Relation { params, .. }
                if self
                    .current_context(graph)
                    .instance
                    .map(|index| self.instance_source_declaration(graph, index))
                    .transpose()?
                    .flatten()
                    .as_deref()
                    == Some(declaration.name.as_str()) =>
            {
                params
            }
            _ => return Err(internal!("評価範囲の元宣言が view/Law でない").into()),
        };
        let (mut base, mut variables) = if let Some(index) = self.current_context(graph).frame {
            let frame = graph
                .frames
                .get(index)
                .ok_or(internal!("元式のframeがない"))?;
            let call_span = self.expression_span(graph, frame.source)?;
            let target = self
                .named_view(
                    *self
                        .indexes
                        .inputs
                        .law()
                        .program()
                        .expressions
                        .get(&call_span)
                        .ok_or(internal!("callの元ASTがない"))?,
                )?
                .ok_or(internal!("call targetがない"))?;
            if target.span != declaration.span {
                return Err(internal!("callee元式が静的targetのbodyでない").into());
            }
            let (expected, variables, base) = self.frame_arguments(graph, index)?;
            if expected != bindings {
                return Err(internal!("calleeの既知束縛が実引数と違う").into());
            }
            (base, variables)
        } else if let Some(index) = self.current_context(graph).instance {
            let request = graph
                .requests
                .get(self.current_context(graph).request)
                .ok_or(internal!("実instance元Requestがない"))?;
            if request.declaration() != Some(declaration.name.as_str())
                && self.instance_source_declaration(graph, index)?.as_deref()
                    != Some(declaration.name.as_str())
            {
                return Err(internal!("instance Sourceが別宣言").into());
            }
            let inputs = self.family_instance_inputs_shared(graph, index)?;
            let (expected, cached_variables, base) = inputs.as_ref();
            if expected != bindings {
                return Err(internal!("Sourceの実instance bindingsが元直積と違う").into());
            }
            if inputs_only {
                (base.clone(), BTreeMap::new())
            } else {
                (base.clone(), cached_variables.clone())
            }
        } else {
            if params.len() != bindings.len() && self.state.universal_context.borrow().is_none() {
                return Err(internal!("評価範囲のparameter束縛数が違う").into());
            }
            if !params
                .iter()
                .filter(|parameter| {
                    bindings
                        .iter()
                        .any(|binding| binding.name == parameter.name)
                })
                .zip(bindings)
                .all(|(parameter, binding)| {
                    parameter.name == binding.name && parameter.ty.erase() == binding.ty
                })
            {
                return Err(internal!("評価範囲の元parameter順・署名が違う").into());
            }
            if bindings.iter().enumerate().any(|(index, binding)| {
                bindings[..index]
                    .iter()
                    .any(|previous| previous.name == binding.name)
                    || !params.iter().any(|parameter| {
                        parameter.name == binding.name && parameter.ty.erase() == binding.ty
                    })
            }) {
                return Err(internal!("評価範囲の固定parameterが重複・余分・異型である").into());
            }
            let mut base = Scope::default();
            base.readings.insert(declaration.reading.clone());
            self.state.merge_architecture_scope(&mut base);
            // Static Sources consume only base below. Authenticate every bound
            // parameter as usual, but collect its value/support only when the
            // later expression analysis will actually consume variables.
            let mut variables = BTreeMap::new();
            for parameter in params {
                self.tick()?;
                let Some(binding) = bindings
                    .iter()
                    .find(|binding| binding.name == parameter.name)
                else {
                    let value = self.universal_parameter_value(
                        parameter.span,
                        &parameter.name,
                        &parameter.ty,
                        &base,
                    )?;
                    variables.insert(parameter.name.clone(), value);
                    continue;
                };
                if parameter.name != binding.name || parameter.ty.erase() != binding.ty {
                    return Err(internal!("評価範囲の元parameter署名が違う").into());
                }
                let value = graph.scalar(binding.value)?;
                let request = graph
                    .requests
                    .get(self.current_context(graph).request)
                    .ok_or(internal!("元束縛Requestがない"))?;
                let check = self.require_owned_binding(graph, request, parameter, binding.value)?;
                if let Some(check) = check {
                    base.merge(&graph.get(check)?.scope);
                }
                // 所属の支持はSourceの検査辺に残す。再使用する値の支持・Scopeは
                // 元producerのまま保ち、consumerの所属確認で書き換えない。
                let selector = graph
                    .requests
                    .get(self.current_context(graph).request)
                    .and_then(|request| {
                        request
                            .arguments
                            .iter()
                            .find(|a| a.name == format!("bind.{}", binding.name))
                    })
                    .map(|argument| &argument.value);
                if let Some(selector @ Selector::Answer { .. }) = selector {
                    self.answer_binding_matches(graph, selector, binding.value, parameter.span)?;
                    if value.ty() != binding.ty {
                        return Err(internal!("元SourceのAnswer束縛のproducer・型が違う").into());
                    }
                    let original = graph.get(binding.value)?;
                    base.merge(&original.scope);
                    if !inputs_only {
                        variables.insert(
                            binding.name.clone(),
                            SourceValue {
                                condition_failed: false,
                                condition_pending: false,
                                symbolic: None,
                                comparison: None,
                                affine: None,
                                scope: base.clone(),
                                known_value: Some(value.clone()),
                                support: original.support.clone(),
                                scalar_scope: Some(original.scope.clone()),
                            },
                        );
                    }
                    self.tick()?;
                    continue;
                }
                if self.object_view_binding(graph, parameter)?.is_some() {
                    self.object_view_binding_matches(graph, parameter, binding.value)?;
                    let original = graph.get(binding.value)?;
                    base.merge(&original.scope);
                    if !inputs_only {
                        variables.insert(
                            binding.name.clone(),
                            SourceValue {
                                condition_failed: false,
                                condition_pending: false,
                                symbolic: None,
                                comparison: None,
                                affine: None,
                                scope: base.clone(),
                                known_value: Some(value.clone()),
                                support: original.support.clone(),
                                scalar_scope: Some(original.scope.clone()),
                            },
                        );
                    }
                    self.tick()?;
                    continue;
                }
                let Scalar::Subject {
                    snapshot,
                    subject,
                    entity,
                } = value
                else {
                    return Err(internal!("未実装の値parameterを評価範囲へ持ち込んでいる").into());
                };
                let actual = self.indexes.subject(snapshot, subject)?;
                if &actual.ty != entity || value.ty() != binding.ty {
                    return Err(internal!("評価範囲の束縛subject型が違う").into());
                }
                let subject_scope = self.indexes.scope(actual, &declaration.reading, None)?;
                if graph.get(binding.value)?.scope != subject_scope {
                    return Err(internal!("束縛subject値の範囲が元宣言・subject由来と違う").into());
                }
                base.merge(&subject_scope);
                if !inputs_only {
                    variables.insert(
                        binding.name.clone(),
                        SourceValue {
                            condition_failed: false,
                            condition_pending: false,
                            symbolic: None,
                            comparison: None,
                            affine: None,
                            scope: base.clone(),
                            known_value: Some(value.clone()),
                            support: Support::sum(self.subject_support(value)?, []),
                            scalar_scope: Some(subject_scope),
                        },
                    );
                }
                self.tick()?;
            }

            if let Some(request) = graph.requests.get(self.current_context(graph).request) {
                if request.declaration() != Some(declaration.name.as_str()) {
                    return Err(internal!("元SourceがRequest宣言と違う").into());
                }
                for binding in bindings {
                    let parameter = params
                        .iter()
                        .find(|p| p.name == binding.name)
                        .ok_or(internal!("元Sourceのparameterがない"))?;
                    if self.object_view_binding(graph, parameter)?.is_some() {
                        self.object_view_binding_matches(graph, parameter, binding.value)?;
                        continue;
                    }
                    let arg = request
                        .arguments
                        .iter()
                        .find(|a| a.name == format!("bind.{}", binding.name))
                        .ok_or(internal!("Requestの元束縛がない"))?;
                    match (&arg.value, graph.scalar(binding.value)?) {
                        (selector @ Selector::Answer { .. }, _) => {
                            let parameter = params
                                .iter()
                                .find(|p| p.name == binding.name)
                                .ok_or(internal!("元Source束縛のparameterがない"))?;
                            self.answer_binding_matches(
                                graph,
                                selector,
                                binding.value,
                                parameter.span,
                            )?;
                        }
                        (
                            Selector::Subject { snapshot, subject },
                            Scalar::Subject {
                                snapshot: s,
                                subject: v,
                                ..
                            },
                        ) if snapshot == s && subject == v => {}
                        _ => return Err(internal!("元Source束縛がRequest実入力と違う").into()),
                    }
                }
            }
            (base, variables)
        };
        self.state.merge_architecture_scope(&mut base);
        if self.current_context(graph).case.is_some() {
            base.completions = true;
        }
        self.universal_extend_scope(&mut base, span)?;
        if self.current_context(graph).instance.is_some()
            && self.state.universal_context.borrow().is_some()
        {
            let request = graph
                .requests
                .get(self.current_context(graph).request)
                .ok_or(internal!("数値rowの元Requestがない"))?;
            if let Some(plan) = self.family_plan(request)? {
                self.family_order_scope(&plan, &mut base)?;
            }
        }
        if inputs_only {
            return Ok(SourceAnalysis {
                condition_failed: false,
                condition_pending: false,
                symbolic: None,
                comparison: None,
                affine: None,
                scope: base,
                known_value: None,
                missing: None,
                support: Support::default(),
                scalar_scope: None,
            });
        }
        // parameter の範囲は全明示束縛を含む。Scalar 自体の由来範囲とは区別する。
        for variable in variables.values_mut() {
            self.tick()?;
            variable.scope = base.clone();
            self.tick()?;
        }
        for (name, rhs) in self.lexical_context(span)? {
            self.tick()?;
            let value = match rhs {
                LexicalOrigin::Universal(id) => {
                    let ExprKind::Quant { var, .. } = &self.indexes.inputs.law().exprs()[id].kind
                    else {
                        unreachable!()
                    };
                    let ty = self.indexes.inputs.law().quantifier_types()[id]
                        .as_ref()
                        .ok_or(internal!("全域binderの型がない"))?;
                    self.universal_parameter_value(var.span, &var.name, ty, &base)?
                }
                LexicalOrigin::Let(rhs) => self.scoped_ast_at(
                    rhs,
                    &variables,
                    &base,
                    &declaration.reading,
                    Some(self.lexical_evaluation_context(graph, rhs)?),
                )?,
                LexicalOrigin::Iteration(comp) => {
                    let index = self
                        .iteration_for(graph, comp)?
                        .ok_or(internal!("元内包binderに実反復がない"))?;
                    let inputs = self.iteration_input(graph, index)?;
                    let member = inputs.1.clone();
                    let analysis = &inputs.2;
                    base.merge(&analysis.scope);
                    for value in variables.values_mut() {
                        value.scope.merge(&base);
                    }
                    SourceValue {
                        condition_failed: false,
                        condition_pending: false,
                        symbolic: None,
                        comparison: None,
                        affine: super::affine::constant(&member, &self.control)?.map(Box::new),
                        scope: base.clone(),
                        known_value: Some(member),
                        support: analysis.support.clone(),
                        scalar_scope: Some(base.clone()),
                    }
                }
                LexicalOrigin::Pattern {
                    matching,
                    arm,
                    binder,
                } => {
                    let ExprKind::Match { scrutinee, .. } =
                        self.indexes.inputs.law().exprs()[matching].kind
                    else {
                        unreachable!()
                    };
                    let mut input = self.scoped_ast_at(
                        scrutinee,
                        &variables,
                        &base,
                        &declaration.reading,
                        Some(self.lexical_evaluation_context(graph, scrutinee)?),
                    )?;
                    if data::select(
                        self.indexes.inputs.law(),
                        matching,
                        input.known_value.as_ref(),
                        &self.control,
                    )? != Some(arm)
                    {
                        return Err(internal!("Sourceが実選択armに属さない").into());
                    }
                    input.known_value = input
                        .known_value
                        .as_ref()
                        .map(|value| data::project(value, &binder.path, &self.control))
                        .transpose()?;
                    input.affine = input
                        .known_value
                        .as_ref()
                        .map(|value| super::affine::constant(value, &self.control))
                        .transpose()?
                        .flatten()
                        .map(Box::new);
                    input.scalar_scope = input.known_value.as_ref().map(|_| input.scope.clone());
                    input
                }
            };
            if variables.insert(name, value).is_some() {
                return Err(internal!("lexical 名が元parameterと重複する").into());
            }
            self.tick()?;
        }
        let dotted = self.dotted_prefix(span)?;
        if let Some(id) = self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(&span)
            .copied()
            .or(dotted.map(|(id, _)| id))
        {
            if let Some(forms) = forms {
                *forms =
                    change_affine::guard_forms(self, id, &variables, &base, &declaration.reading)?;
            }
            let SourceValue {
                condition_failed,
                condition_pending,
                symbolic,
                comparison,
                scope,
                known_value,
                affine,
                support,
                scalar_scope,
            } = if let Some((_, count)) = dotted {
                self.scoped_dotted(id, count, &variables, &base, &declaration.reading)?
            } else {
                self.scoped_ast(id, &variables, &base, &declaration.reading)?
            };
            let direct_field = match &self.indexes.inputs.law().exprs()[id].kind {
                ExprKind::Dotted(parts) if dotted.is_some_and(|(_, count)| count > 1) => {
                    let count = dotted.ok_or(internal!("元prefixの長さがない"))?.1;
                    Some((
                        self.scoped_dotted(id, count - 1, &variables, &base, &declaration.reading)?
                            .known_value,
                        parts[count - 1].name.as_str(),
                    ))
                }
                ExprKind::Field { base: owner, name } => Some((
                    self.scoped_ast(*owner, &variables, &base, &declaration.reading)?
                        .known_value,
                    name.name.as_str(),
                )),
                _ => None,
            };
            let mut missing = if let Some((
                Some(Scalar::Subject {
                    ref snapshot,
                    ref subject,
                    ref entity,
                }),
                name,
            )) = direct_field
            {
                let field = self.indexes.field(
                    &self.state,
                    snapshot,
                    subject,
                    &format!("{entity}.{name}"),
                )?;
                let fact = Fact::from(archsig_input::archmap::FactData {
                    snapshot: snapshot.clone(),
                    subject: subject.clone(),
                    field: Some(field.name.clone()),
                    atom: None,
                });
                if matches!(&field.slot, Slot::Missing)
                    && self.state.architecture_value_reference(&fact).is_none()
                {
                    Some(PendingMissing { fact })
                } else {
                    None
                }
            } else {
                None
            };
            if missing.is_none() && self.builtin(id)? == Some("path") {
                let ExprKind::Call { args, .. } = &self.indexes.inputs.law().exprs()[id].kind
                else {
                    unreachable!()
                };
                if let Some(value) = self
                    .scoped_ast(args[0], &variables, &base, &declaration.reading)?
                    .known_value
                {
                    missing = self
                        .internal_path(id, &[value])?
                        .missing
                        .into_iter()
                        .next()
                        .map(|fact| PendingMissing { fact });
                }
            }
            return Ok(SourceAnalysis {
                condition_failed,
                condition_pending,
                symbolic,
                comparison,
                affine,
                scope,
                known_value,
                missing,
                support,
                scalar_scope,
            });
        }
        Err(internal!("評価範囲に元AST/prefix以外のfragmentがある").into())
    }
    fn subject_support(&self, value: &Scalar) -> Result<Vec<Fact>, ValidationFailure> {
        let Scalar::Subject {
            snapshot,
            subject,
            entity,
        } = value
        else {
            return Err(internal!("支持の元parameterがRefでない").into());
        };
        if self.indexes.subject(snapshot, subject)?.ty != *entity {
            return Err(internal!("支持の元subject型が違う").into());
        }
        Ok(vec![Fact::from(archsig_input::archmap::FactData {
            snapshot: snapshot.clone(),
            subject: subject.clone(),
            field: None,
            atom: None,
        })])
    }
    fn copy_variables(
        &self,
        variables: &BTreeMap<String, SourceValue>,
    ) -> Result<BTreeMap<String, SourceValue>, ValidationFailure> {
        let mut copy = BTreeMap::new();
        for (name, value) in variables {
            self.tick()?;
            copy.insert(name.clone(), value.clone());
            self.tick()?;
        }
        Ok(copy)
    }
    fn scoped_ast_at(
        &self,
        id: usize,
        variables: &BTreeMap<String, SourceValue>,
        base: &Scope,
        reading: &str,
        context: Option<super::call::Context>,
    ) -> Result<SourceValue, ValidationFailure> {
        let previous = self.state.scoped_context.scoped(context);
        let result = self.scoped_ast(id, variables, base, reading);
        previous.restore();
        result
    }
    fn scoped_dotted(
        &self,
        id: usize,
        count: usize,
        variables: &BTreeMap<String, SourceValue>,
        base: &Scope,
        reading: &str,
    ) -> Result<SourceValue, ValidationFailure> {
        self.tick()?;
        let expression = &self.indexes.inputs.law().program().nodes[id];
        let lexical = expression
            .lexical
            .as_ref()
            .ok_or(internal!("範囲検査の未知lexical名"))?;
        if count == 0 || count > lexical.projections.len() + 1 {
            return Err(internal!("範囲検査のprefix長が違う").into());
        }
        let mut result = variables
            .get(&lexical.name)
            .ok_or(internal!("範囲検査の未知lexical名"))?
            .clone();
        let projects = match lexical.source {
            archsig_input::law::ir::BindingSource::Parameter
            | archsig_input::law::ir::BindingSource::Let => false,
            archsig_input::law::ir::BindingSource::Iteration
            | archsig_input::law::ir::BindingSource::Pattern => true,
            archsig_input::law::ir::BindingSource::TypeQuantifier => {
                !self.universal_symbolic_type(&lexical.ty)?
            }
        };
        if projects {
            result.scope.merge(base);
            result.scalar_scope = result.known_value.as_ref().map(|_| result.scope.clone());
        }
        for projection in lexical.projections.iter().take(count - 1) {
            self.tick()?;
            result = self.scoped_field(
                result,
                &projection.name,
                base,
                reading,
                (expression.span.0, projection.span.1),
            )?;
            self.tick()?;
        }
        self.tick()?;
        Ok(result)
    }
    fn symbolic_source(
        &self,
        id: usize,
        variables: &BTreeMap<String, SourceValue>,
        base: &Scope,
        reading: &str,
    ) -> Result<super::term::affine::Value, ValidationFailure> {
        use super::term::affine::Value;
        self.tick()?;
        let value = self.scoped_ast(id, variables, base, reading)?;
        if let Some(v) = value.known_value {
            return Ok(Value::Known(v));
        }
        if let Some(v) = value.affine {
            return Ok(Value::Number(*v));
        }
        if let Some(v) = value.symbolic {
            return Ok(*v);
        }
        let law = self.indexes.inputs.law();
        Ok(match &law.program().nodes[id].kind {
            ExprKind::Tuple(items) => Value::Tuple(
                items
                    .iter()
                    .map(|i| self.symbolic_source(*i, variables, base, reading))
                    .collect::<Result<_, _>>()?,
            ),
            ExprKind::Group(i) => self.symbolic_source(*i, variables, base, reading)?,
            ExprKind::Index {
                base: input, index, ..
            } => match self.symbolic_source(*input, variables, base, reading)? {
                Value::Tuple(ref v) => v
                    .get(*index)
                    .ok_or(internal!("アフィン実引数のTuple位置が違う"))?
                    .clone(),
                _ => Value::Unsupported(
                    law.expr_type(id)
                        .ok_or(internal!("実引数型がない"))?
                        .clone(),
                ),
            },
            ExprKind::Call { callee, .. }
                if matches!(law.expr_type(*callee), Some(Type::Term(..))) =>
            {
                self.scoped_term_value(id, variables, base, reading)?
            }
            _ => Value::Unsupported(
                law.expr_type(id)
                    .ok_or(internal!("アフィン実引数の元型がない"))?
                    .clone(),
            ),
        })
    }
    fn scoped_term_value(
        &self,
        id: usize,
        variables: &BTreeMap<String, SourceValue>,
        base: &Scope,
        reading: &str,
    ) -> Result<super::term::affine::Value, ValidationFailure> {
        use super::term::affine::Value;
        self.tick()?;
        let law = self.indexes.inputs.law();
        let ExprKind::Call { callee, args } = &law.program().nodes[id].kind else {
            return Err(internal!("Term元callがない").into());
        };
        let source = self.scoped_ast(*callee, variables, base, reading)?;
        let Some(Scalar::Term(ref f)) = source.known_value else {
            return Ok(Value::Unsupported(
                law.expr_type(id)
                    .ok_or(internal!("Term元戻り型がない"))?
                    .clone(),
            ));
        };
        let args = args
            .iter()
            .map(|i| self.symbolic_source(*i, variables, base, reading))
            .collect::<Result<Vec<_>, _>>()?;
        let assembly = self.state.assembly_domains.borrow().is_some();
        let finite = self.state.finite_domain_reads.borrow().is_some();
        if !assembly && !finite {
            return f.apply_symbolic(&args, law, &self.control);
        }
        let position = std::cell::Cell::new(0);
        self.in_assembly_occurrence(id, None, || {
            f.apply_symbolic_with_domains(
                &args,
                law,
                &self.control,
                Some(&|kind, name, ty, span, members| {
                    let index = position.get();
                    position.set(index + 1);
                    let descriptor = Quantifier {
                        kind,
                        name: name.into(),
                        ty: ty.clone(),
                        domain: None,
                        occurrence: span,
                        assembly_instance: None,
                        context: self.state.scoped_context.get(),
                    };
                    if let Some(domains) = self.state.finite_domain_reads.borrow_mut().as_mut()
                        && let Some(members) = members
                    {
                        domains.push((descriptor.clone(), members.to_vec()));
                    }
                    if let Some(trace) = self.state.assembly_domains.borrow_mut().as_mut() {
                        trace.term_scope.add_quantifier(descriptor.clone());
                    }
                    self.in_assembly_occurrence(id, Some(index), || {
                        self.capture_assembly_domain(&descriptor, Some(&source), members, false)
                    })
                }),
            )
        })
    }
    // 通常Evaluatorと数値guardが同じ選択arm・pattern束縛を使う。
    fn scoped_match_bindings(
        &self,
        id: usize,
        input: &SourceValue,
        variables: &BTreeMap<String, SourceValue>,
    ) -> Result<Option<ScopedMatchBindings>, ValidationFailure> {
        let ExprKind::Match { scrutinee, arms } =
            &self.indexes.inputs.law().program().nodes[id].kind
        else {
            return Err(internal!("束縛の元式がmatchでない").into());
        };
        use super::term::affine::Value;
        let selection = if let Some(value) = &input.known_value {
            match data::select(self.indexes.inputs.law(), id, Some(value), &self.control)? {
                Some(arm) => Some((
                    arm,
                    data::bindings(self.indexes.inputs.law(), id, arm, value, &self.control)?
                        .into_iter()
                        .map(|(name, value)| (name, Value::Known(value)))
                        .collect(),
                )),
                None => None,
            }
        } else {
            let ty = self
                .indexes
                .inputs
                .law()
                .expr_type(*scrutinee)
                .ok_or(internal!("検査済matchの元型がない"))?;
            let value = input
                .symbolic
                .as_deref()
                .cloned()
                .unwrap_or_else(|| Value::Unsupported(ty.clone()));
            data::select_partial(
                arms,
                &value,
                &self.control,
                &Value::data_parts,
                &|span, c| data::resolved(self.indexes.inputs.law(), span, c),
            )?
        };
        let Some((arm, bindings)) = selection else {
            return Ok(None);
        };
        let mut local = self.copy_variables(variables)?;
        for (name, value) in bindings {
            let (known, symbolic, affine) = match &value {
                Value::Known(value) => (Some(value.clone()), None, None),
                _ => {
                    let known = value.known(&self.control)?;
                    let affine = value.number(&self.control)?.map(Box::new);
                    (known, Some(Box::new(value)), affine)
                }
            };
            if local
                .insert(
                    name,
                    SourceValue {
                        condition_failed: false,
                        condition_pending: false,
                        symbolic,
                        comparison: None,
                        affine,
                        scope: input.scope.clone(),
                        known_value: known.clone(),
                        support: input.support.clone(),
                        scalar_scope: known.map(|_| input.scope.clone()),
                    },
                )
                .is_some()
            {
                return Err(internal!("pattern名が重複する").into());
            }
        }
        Ok(Some((arm, local)))
    }
    fn scoped_ast(
        &self,
        id: usize,
        variables: &BTreeMap<String, SourceValue>,
        base: &Scope,
        reading: &str,
    ) -> Result<SourceValue, ValidationFailure> {
        let recording = self
            .state
            .evaluation_capture
            .borrow()
            .as_ref()
            .is_some_and(|capture| !capture.stack.is_empty() || capture.selected.contains(&id));
        if !recording {
            return self.scoped_ast_cached(id, variables, base, reading);
        }
        self.state
            .evaluation_capture
            .borrow_mut()
            .as_mut()
            .ok_or(internal!("評価出現収集がない"))?
            .stack
            .push(quotient_evaluation::EvaluationFrame::default());
        let result = self.scoped_ast_cached(id, variables, base, reading);
        let mut capture = self.state.evaluation_capture.borrow_mut();
        let capture = capture.as_mut().ok_or(internal!("評価出現収集が消えた"))?;
        let frame = capture.stack.pop().ok_or(internal!("評価出現の親がない"))?;
        let children = frame.children;
        if let Ok(value) = &result {
            let residual = if let ExprKind::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } = self.indexes.inputs.law().exprs()[id].kind
            {
                let ty = self
                    .indexes
                    .inputs
                    .law()
                    .expr_type(lhs)
                    .ok_or(internal!("残差の元型がない"))?;
                if numeric::is_numeric_type(ty, &self.control)? {
                    let child_value = |id| {
                        children
                            .iter()
                            .map(|i| &capture.nodes[*i])
                            .find(|n| n.expression == id)
                            .and_then(|n| n.value.as_ref())
                    };
                    child_value(lhs)
                        .zip(child_value(rhs))
                        .map(|(left, right)| {
                            numeric::binary(BinOp::Sub, left, right, &self.control)
                        })
                        .transpose()?
                } else {
                    None
                }
            } else {
                None
            };
            let index = capture.nodes.len();
            capture.nodes.push(quotient_evaluation::EvaluationNode {
                expression: id,
                bindings: variables
                    .iter()
                    .filter_map(|(name, v)| {
                        v.known_value.as_ref().map(|v| (name.clone(), v.clone()))
                    })
                    .collect(),
                value: value.known_value.clone(),
                residual,
                scope: value.scope.clone(),
                children,
                finite_bindings: frame.finite_bindings,
            });
            if let Some(parent) = capture.stack.last_mut() {
                parent.children.push(index);
            } else {
                capture.roots.push(index);
            }
        }
        result
    }
    fn scoped_ast_cached(
        &self,
        id: usize,
        variables: &BTreeMap<String, SourceValue>,
        base: &Scope,
        reading: &str,
    ) -> Result<SourceValue, ValidationFailure> {
        stacker::maybe_grow(256 * 1024, 1024 * 1024, || {
            self.tick()?;
            // 記録中は値だけのmemoを使えない。導出の再評価に不要なキー・値の
            // 複製も行わず、欠測の収集とcapture自体は通常どおり実行する。
            let recording = self.state.unresolved_read_positions.get().is_some()
                || self.state.finite_domain_reads.borrow().is_some()
                || self
                    .state
                    .evaluation_capture
                    .borrow()
                    .as_ref()
                    .is_some_and(|capture| !capture.stack.is_empty());
            let key = if recording {
                None
            } else {
                Some(ScopedKey {
                    value_read: self.state.value_read.get(),
                    expression: id,
                    variables: self.copy_variables(variables)?,
                    base: base.clone(),
                    reading: reading.into(),
                    context: self.state.context.get(),
                    scoped: self.state.scoped_context.get(),
                    universal: self.state.universal_context.borrow().clone(),
                    completions: self.state.completion_values.borrow().clone(),
                })
            };
            let collecting = key.is_some() && self.state.primitive_reads.borrow().is_some();
            let cached = if let Some(key) = &key {
                let values = self.results.scoped_values.borrow();
                match values.get(&id) {
                    Some((candidate, value, missing, primitive))
                        if (!collecting || primitive.is_some())
                            && validation_identity::key(candidate, key, &self.control)? =>
                    {
                        let value = value.clone();
                        // 保存集合を借りて親へ複写し、中間集合を作らない。
                        // hit後のtickは、このmemo借用を解放した後に行う。
                        if let Some(reads) = self.state.missing_slot_reads.borrow_mut().as_mut() {
                            reads.extend(missing.iter().cloned());
                        }
                        if collecting
                            && let (Some(primitive), Some(reads)) =
                                (primitive, self.state.primitive_reads.borrow_mut().as_mut())
                        {
                            reads.extend(primitive.iter().cloned());
                        }
                        Some(value)
                    }
                    _ => None,
                }
            } else {
                None
            };
            if let Some(value) = cached {
                self.tick()?;
                return Ok(value);
            }
            let outer = self.state.missing_slot_reads.scoped(Some(BTreeSet::new()));
            // 既に有効なcollectorだけを分離し、非収集中やcaptureの評価条件は変えない。
            let outer_primitive =
                collecting.then(|| self.state.primitive_reads.scoped(Some(BTreeSet::new())));
            let value = self.scoped_ast_uncached(id, variables, base, reading);
            let primitive = outer_primitive
                .map(|outer| {
                    outer
                        .restore()
                        .ok_or(internal!("評価の原始読取り収集がない"))
                })
                .transpose()?;
            if let (Some(primitive), Some(reads)) =
                (&primitive, self.state.primitive_reads.borrow_mut().as_mut())
            {
                reads.extend(primitive.iter().cloned());
            }
            let missing = outer
                .restore()
                .ok_or(internal!("評価の不足位置収集がない"))?;
            if let Some(reads) = self.state.missing_slot_reads.borrow_mut().as_mut() {
                reads.extend(missing.iter().cloned());
            }
            let value = value?;
            self.tick()?;
            if let Some(key) = key {
                self.results
                    .scoped_values
                    .borrow_mut()
                    .insert(id, (key, value.clone(), missing, primitive));
            }
            Ok(value)
        })
    }
    fn scoped_ast_uncached(
        &self,
        id: usize,
        variables: &BTreeMap<String, SourceValue>,
        base: &Scope,
        reading: &str,
    ) -> Result<SourceValue, ValidationFailure> {
        stacker::maybe_grow(256 * 1024, 1024 * 1024, || {
            self.tick()?;
            let expression = &self.indexes.inputs.law().program().nodes[id];
            if matches!(&expression.kind, ExprKind::Quant { .. }) {
                return self.scoped_quantified(id, variables, base, reading);
            }
            let mut result = match &expression.kind {
                ExprKind::Int(n) => SourceValue {
                    condition_failed: false,
                    condition_pending: false,
                    symbolic: None,
                    comparison: None,
                    affine: None,
                    scope: base.clone(),
                    known_value: Some(numeric::literal(
                        n,
                        self.indexes
                            .inputs
                            .law()
                            .expr_type(id)
                            .ok_or(internal!("literal の型がない"))?,
                        &self.control,
                    )?),
                    support: vec![].into(),
                    scalar_scope: Some(base.clone()),
                },
                ExprKind::Bool(b) => SourceValue {
                    condition_failed: false,
                    condition_pending: false,
                    symbolic: None,
                    comparison: None,
                    affine: None,
                    scope: base.clone(),
                    known_value: Some(Scalar::Bool(*b)),
                    support: vec![].into(),
                    scalar_scope: Some(base.clone()),
                },
                ExprKind::Dotted(_)
                    if data::expression(self.indexes.inputs.law(), id, &self.control)?
                        .is_some() =>
                {
                    SourceValue {
                        condition_failed: false,
                        condition_pending: false,
                        symbolic: None,
                        comparison: None,
                        affine: None,
                        scope: base.clone(),
                        known_value: self.composite_value(id, &[])?,
                        support: vec![].into(),
                        scalar_scope: Some(base.clone()),
                    }
                }
                ExprKind::Dotted(parts) => {
                    self.scoped_dotted(id, parts.len(), variables, base, reading)?
                }
                ExprKind::Field { base: owner, .. } => self.scoped_field(
                    self.scoped_ast(*owner, variables, base, reading)?,
                    expression
                        .field
                        .as_ref()
                        .ok_or(internal!("元fieldの静的解決がない"))?,
                    base,
                    reading,
                    expression.span,
                )?,
                ExprKind::Family { owner, .. } => self.scoped_owned_family(
                    id,
                    self.scoped_ast(*owner, variables, base, reading)?,
                    reading,
                )?,
                ExprKind::Group(child) => self.scoped_ast(*child, variables, base, reading)?,
                ExprKind::Unary { op, operand } => {
                    let ty = self
                        .indexes
                        .inputs
                        .law()
                        .expr_type(id)
                        .ok_or(internal!("単項元式の型がない"))?;
                    if !((*op == UnOp::Neg && numeric::is_numeric_type(ty, &self.control)?)
                        || (*op == UnOp::Not && ty == &Type::Bool))
                    {
                        return Err(ValidationFailure::UnsupportedExpression {
                            location: Location::Law {
                                span: expression.span,
                            },
                            feature: "対応済み数値/Bool単項演算以外".into(),
                        });
                    }
                    let SourceValue {
                        condition_failed,
                        condition_pending,
                        scope,
                        known_value,
                        affine,
                        support,
                        ..
                    } = self.scoped_ast(*operand, variables, base, reading)?;
                    let affine =
                        super::affine::unary(*op, affine.as_deref(), &self.control)?.map(Box::new);
                    let known_value = known_value
                        .as_ref()
                        .map(|value| unary(*op, value, &self.control))
                        .transpose()?;
                    let known_value = match known_value {
                        Some(value) => Some(value),
                        None => affine
                            .as_ref()
                            .map(|form| form.value(&self.control))
                            .transpose()?
                            .flatten(),
                    };
                    let scalar_scope = known_value.as_ref().map(|_| scope.clone());
                    SourceValue {
                        condition_failed,
                        condition_pending,
                        symbolic: None,
                        comparison: None,
                        affine,
                        scope,
                        known_value,
                        support,
                        scalar_scope,
                    }
                }
                ExprKind::Binary { .. } => self.scoped_binary(id, variables, base, reading)?,
                ExprKind::Comprehension {
                    elem,
                    var,
                    domain,
                    filter,
                    ..
                } => {
                    let output = self
                        .indexes
                        .inputs
                        .law()
                        .expr_type(id)
                        .ok_or(internal!("内包結果型がない"))?;
                    if !data::supported(output, self.indexes.inputs.law(), &self.control)? {
                        return Err(ValidationFailure::UnsupportedExpression {
                            location: Location::Law {
                                span: expression.span,
                            },
                            feature: "未対応payload・型または再帰Dataの内包".into(),
                        });
                    }
                    let input = self.scoped_ast(*domain, variables, base, reading)?;
                    let Some(container) = input.known_value.as_ref() else {
                        return Ok(SourceValue {
                            condition_pending: input.condition_pending
                                || self.fixed_assembly_read(),
                            symbolic: None,
                            comparison: None,
                            affine: None,
                            scalar_scope: None,
                            ..input
                        });
                    };
                    let items = match container {
                        Scalar::List { items, .. } | Scalar::Set { items, .. } => items,
                        _ => return Err(internal!("内包元域がList/Setでない").into()),
                    };
                    let mut condition_failed = input.condition_failed;
                    let mut condition_pending = input.condition_pending;
                    let mut scope = input.scope.clone();
                    let mut support_factors = vec![input.support.clone()];
                    let mut values = Vec::new();
                    let mut known = true;
                    for position in data::comprehension_positions(container, output, &self.control)?
                    {
                        self.tick()?;
                        let item = &items[position];
                        let mut local = self.copy_variables(variables)?;
                        for value in local.values_mut() {
                            value.scope.merge(&input.scope);
                        }
                        if local
                            .insert(
                                var.name.clone(),
                                SourceValue {
                                    condition_failed: false,
                                    condition_pending: false,
                                    symbolic: None,
                                    comparison: None,
                                    affine: None,
                                    scope: input.scope.clone(),
                                    known_value: Some(item.clone()),
                                    support: input.support.clone(),
                                    scalar_scope: Some(input.scope.clone()),
                                },
                            )
                            .is_some()
                        {
                            return Err(internal!("内包binderが重複する").into());
                        }
                        let condition = if let Some(filter) = filter {
                            let value = self.in_assembly_occurrence(id, Some(position), || {
                                self.scoped_ast_at(*filter, &local, &input.scope, reading, None)
                            })?;
                            condition_failed |= value.condition_failed;
                            condition_pending |= value.condition_pending;
                            scope.merge(&value.scope);
                            support_factors.push(value.support);
                            match value.known_value.as_ref() {
                                Some(Scalar::Bool(b)) => Some(*b),
                                None => None,
                                _ => return Err(internal!("内包filterがBoolでない").into()),
                            }
                        } else {
                            Some(true)
                        };
                        match condition {
                            Some(true) => {
                                let value =
                                    self.in_assembly_occurrence(id, Some(position), || {
                                        self.scoped_ast_at(
                                            *elem,
                                            &local,
                                            &input.scope,
                                            reading,
                                            None,
                                        )
                                    })?;
                                condition_failed |= value.condition_failed;
                                condition_pending |= value.condition_pending;
                                scope.merge(&value.scope);
                                support_factors.push(value.support);
                                if let Some(value) = value.known_value {
                                    values.push(value);
                                } else {
                                    known = false;
                                }
                            }
                            Some(false) => {}
                            None => {
                                condition_pending |= self.fixed_assembly_read();
                                known = false;
                            }
                        }
                        self.tick()?;
                    }
                    let support = Support::sum(vec![], support_factors);
                    let known_value = if known {
                        Some(data::comprehension_value(output, values, &self.control)?)
                    } else {
                        None
                    };
                    SourceValue {
                        condition_failed,
                        condition_pending,
                        symbolic: None,
                        comparison: None,
                        affine: None,
                        scalar_scope: known_value.as_ref().map(|_| scope.clone()),
                        scope,
                        known_value,
                        support,
                    }
                }
                ExprKind::Match { scrutinee, arms } => {
                    let input = self.scoped_ast(*scrutinee, variables, base, reading)?;
                    let Some((arm, local)) = self.scoped_match_bindings(id, &input, variables)?
                    else {
                        return Ok(SourceValue {
                            condition_pending: input.condition_pending
                                || self.fixed_assembly_read(),
                            symbolic: None,
                            comparison: None,
                            affine: None,
                            scalar_scope: None,
                            ..input
                        });
                    };
                    let body = self.scoped_ast(arms[arm].body, &local, base, reading)?;
                    let mut scope = input.scope;
                    scope.merge(&body.scope);
                    let support = Support::sum(vec![], [input.support, body.support]);
                    SourceValue {
                        condition_failed: input.condition_failed || body.condition_failed,
                        condition_pending: input.condition_pending || body.condition_pending,
                        symbolic: body.symbolic,
                        comparison: body.comparison,
                        affine: body.affine,
                        scalar_scope: body.known_value.as_ref().map(|_| scope.clone()),
                        scope,
                        known_value: body.known_value,
                        support,
                    }
                }
                ExprKind::Let { name, value, body } => {
                    let rhs = self.scoped_ast(*value, variables, base, reading)?;
                    if self.fixed_assembly_read() && (rhs.condition_failed || rhs.condition_pending)
                    {
                        return Ok(SourceValue {
                            known_value: None,
                            symbolic: None,
                            comparison: None,
                            affine: None,
                            scalar_scope: None,
                            ..rhs
                        });
                    }
                    let mut local = self.copy_variables(variables)?;
                    if local.insert(name.name.clone(), rhs.clone()).is_some() {
                        return Err(internal!("let 名が重複する").into());
                    }
                    let body = self.scoped_ast(*body, &local, base, reading)?;
                    let condition_failed = rhs.condition_failed || body.condition_failed;
                    let condition_pending = rhs.condition_pending || body.condition_pending;
                    let mut scope = rhs.scope;
                    scope.merge(&body.scope);
                    let support = Support::sum(vec![], [rhs.support, body.support]);
                    let symbolic = body.symbolic;
                    let affine = body.affine;
                    let comparison = body.comparison;
                    let known_value = body.known_value;
                    let scalar_scope = known_value.as_ref().map(|_| scope.clone());
                    SourceValue {
                        condition_failed,
                        condition_pending,
                        symbolic,
                        comparison,
                        affine,
                        scope,
                        support,
                        known_value,
                        scalar_scope,
                    }
                }
                ExprKind::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    let condition = self.scoped_ast(*cond, variables, base, reading)?;
                    // A selected assembly reads the actual branch at the fixed point.
                    if self.fixed_assembly_read() {
                        let Some(Scalar::Bool(take)) = condition.known_value.as_ref() else {
                            return Ok(SourceValue {
                                condition_failed: condition.condition_failed,
                                condition_pending: true,
                                scope: condition.scope,
                                support: condition.support,
                                symbolic: None,
                                comparison: None,
                                affine: None,
                                known_value: None,
                                scalar_scope: None,
                            });
                        };
                        if condition.condition_failed || condition.condition_pending {
                            return Ok(SourceValue {
                                known_value: None,
                                symbolic: None,
                                comparison: None,
                                affine: None,
                                scalar_scope: None,
                                ..condition
                            });
                        }
                        let branch = if *take { *then_branch } else { *else_branch };
                        let mut value = self.scoped_ast(branch, variables, base, reading)?;
                        value.condition_failed |= condition.condition_failed;
                        value.condition_pending |= condition.condition_pending;
                        let mut scope = condition.scope;
                        scope.merge(&value.scope);
                        value.scope = scope;
                        value.scalar_scope =
                            value.known_value.as_ref().map(|_| value.scope.clone());
                        value.support = Support::sum(vec![], [value.support, condition.support]);
                        return Ok(value);
                    }
                    // localの必要欠測だけを選択枝へ制限する。両枝の評価・出現記録は保つ。
                    let (left, right) = if self.state.value_read.get()
                        && let Some(Scalar::Bool(take)) = condition.known_value.as_ref()
                    {
                        let outer = self.state.missing_slot_reads.scoped(Some(BTreeSet::new()));
                        let values = (|| -> Result<_, ValidationFailure> {
                            let left = self.scoped_ast(*then_branch, variables, base, reading)?;
                            let left_missing = self
                                .state
                                .missing_slot_reads
                                .replace(Some(BTreeSet::new()))
                                .ok_or(internal!("条件式の不足位置収集がない"))?;
                            let right = self.scoped_ast(*else_branch, variables, base, reading)?;
                            if *take {
                                self.state.missing_slot_reads.replace(Some(left_missing));
                            }
                            Ok((left, right))
                        })();
                        let missing = outer
                            .restore()
                            .ok_or(internal!("条件式の不足位置収集が消えた"))?;
                        if let Some(outer) = self.state.missing_slot_reads.borrow_mut().as_mut() {
                            outer.extend(missing);
                        }
                        values?
                    } else {
                        (
                            self.scoped_ast(*then_branch, variables, base, reading)?,
                            self.scoped_ast(*else_branch, variables, base, reading)?,
                        )
                    };
                    let known_value = conditional_branch(
                        condition.known_value.as_ref(),
                        left.known_value.as_ref(),
                        right.known_value.as_ref(),
                        self.indexes.inputs.law(),
                        &self.control,
                    )?;
                    let symbolic = match condition.known_value.as_ref() {
                        Some(Scalar::Bool(true)) => left.symbolic.clone(),
                        Some(Scalar::Bool(false)) => right.symbolic.clone(),
                        _ => match (&left.symbolic, &right.symbolic) {
                            (Some(a), Some(b))
                                if super::term::affine::pointwise_equal(
                                    a,
                                    b,
                                    self.indexes.inputs.law(),
                                    &self.control,
                                )? == Some(true) =>
                            {
                                Some(a.clone())
                            }
                            _ => None,
                        },
                    };
                    let affine = match condition.known_value.as_ref() {
                        Some(Scalar::Bool(true)) => left.affine,
                        Some(Scalar::Bool(false)) => right.affine,
                        _ => None,
                    };
                    let comparison = match condition.known_value.as_ref() {
                        Some(Scalar::Bool(true)) => left.comparison,
                        Some(Scalar::Bool(false)) => right.comparison,
                        _ => None,
                    };
                    let condition_failed = condition.condition_failed
                        || match condition.known_value.as_ref() {
                            Some(Scalar::Bool(true)) => left.condition_failed,
                            Some(Scalar::Bool(false)) => right.condition_failed,
                            _ => left.condition_failed || right.condition_failed,
                        };
                    let condition_pending = condition.condition_pending
                        || match condition.known_value.as_ref() {
                            Some(Scalar::Bool(true)) => left.condition_pending,
                            Some(Scalar::Bool(false)) => right.condition_pending,
                            _ => left.condition_pending || right.condition_pending,
                        };
                    let mut scope = condition.scope;
                    scope.merge(&left.scope);
                    scope.merge(&right.scope);
                    let support =
                        Support::sum(vec![], [condition.support, left.support, right.support]);
                    let scalar_scope = known_value.as_ref().map(|_| scope.clone());
                    SourceValue {
                        condition_failed,
                        condition_pending,
                        symbolic,
                        comparison,
                        affine,
                        scope,
                        support,
                        known_value,
                        scalar_scope,
                    }
                }
                ExprKind::Call { args, .. } if self.named_view(id)?.is_some() => {
                    let declaration = self.named_view(id)?.ok_or(internal!("named viewがない"))?;
                    let archsig_input::law::model::Signature::View {
                        params,
                        body,
                        returns,
                    } = &declaration.signature
                    else {
                        unreachable!()
                    };
                    let mut local = BTreeMap::new();
                    let mut call_base = base.clone();
                    call_base.readings.insert(declaration.reading.clone());
                    let mut support_own = Vec::new();
                    let mut support_factors = Vec::new();
                    let mut arguments = Vec::new();
                    let owned = self.owns_call(id)?;
                    for (parameter, &arg) in params.iter().zip(args) {
                        self.tick()?;
                        let value = self.scoped_ast(arg, variables, base, reading)?;
                        call_base.merge(&value.scope);
                        support_factors.push(value.support.clone());
                        if owned {
                            arguments.push(Self::owned_source_argument(
                                &value.known_value,
                                value.symbolic.as_deref(),
                                &parameter.ty,
                            ));
                        }
                        local.insert(parameter.name.clone(), value);
                    }
                    let inherited_failure = local.values().any(|v| v.condition_failed);
                    let inherited_pending = local.values().any(|v| v.condition_pending);
                    let mut checks = if inherited_failure {
                        owned_call::Checks {
                            blocked: true,
                            ..Default::default()
                        }
                    } else {
                        self.owned_call_checks(declaration, &arguments, None, expression.span)?
                    };
                    checks.blocked |= inherited_pending;
                    call_base.merge(&checks.scope);
                    support_own.extend(checks.support);
                    if checks.failure.is_some() || checks.blocked {
                        let condition_failed = inherited_failure || checks.failure.is_some();
                        let condition_pending = inherited_pending || checks.blocked;
                        let support = Support::sum(support_own, support_factors);
                        if let Some(failure) = &checks.failure {
                            let flat = support.to_flat_facts(&self.control)?;
                            self.capture_assembly_condition(
                                expression.span,
                                "View実引数のownerが一致しない",
                                failure,
                                &flat,
                            );
                        }
                        return Ok(SourceValue {
                            condition_failed,
                            condition_pending,
                            symbolic: None,
                            comparison: None,
                            affine: None,
                            scalar_scope: None,
                            scope: call_base,
                            known_value: None,
                            support,
                        });
                    }
                    for value in local.values_mut() {
                        value.scope.merge(&call_base);
                    }
                    let body = self.in_assembly_occurrence(id, None, || {
                        self.scoped_ast_at(
                            *body,
                            &local,
                            &call_base,
                            &declaration.reading,
                            self.universal_call_context(id),
                        )
                    })?;
                    call_base.merge(&body.scope);
                    support_factors.push(body.support);
                    let returned = Self::owned_source_argument(
                        &body.known_value,
                        body.symbolic.as_deref(),
                        returns,
                    );
                    let checks = self.owned_call_checks(
                        declaration,
                        &arguments,
                        Some(&returned),
                        expression.span,
                    )?;
                    call_base.merge(&checks.scope);
                    support_own.extend(checks.support);
                    let support = Support::sum(support_own, support_factors);
                    if let Some(failure) = &checks.failure {
                        let flat = support.to_flat_facts(&self.control)?;
                        self.capture_assembly_condition(
                            expression.span,
                            "View戻り値のownerが一致しない",
                            failure,
                            &flat,
                        );
                    }
                    let failed = checks.failure.is_some() || checks.blocked;
                    SourceValue {
                        condition_failed: body.condition_failed || checks.failure.is_some(),
                        condition_pending: body.condition_pending || checks.blocked,
                        symbolic: if failed { None } else { body.symbolic },
                        comparison: if failed { None } else { body.comparison },
                        affine: if failed { None } else { body.affine },
                        scalar_scope: if failed {
                            None
                        } else {
                            body.known_value.as_ref().map(|_| call_base.clone())
                        },
                        scope: call_base,
                        known_value: if failed { None } else { body.known_value },
                        support,
                    }
                }
                ExprKind::Fn { .. }
                | ExprKind::Tuple(_)
                | ExprKind::ListLit { .. }
                | ExprKind::SetLit { .. }
                | ExprKind::None(_)
                | ExprKind::Some(_)
                | ExprKind::Unit
                | ExprKind::Str(_)
                | ExprKind::Index { .. }
                | ExprKind::Call { .. } => {
                    let children = self.composite_children(id)?.ok_or_else(|| {
                        ValidationFailure::UnsupportedExpression {
                            location: Location::Law {
                                span: expression.span,
                            },
                            feature: "数値組・射影・rat 以外の構成".into(),
                        }
                    })?;
                    use super::term::affine::Value as SymbolicValue;
                    let data_constructor = match self.indexes.inputs.law().expr_type(id) {
                        Some(Type::Data(family)) => {
                            data::expression(self.indexes.inputs.law(), id, &self.control)?
                                .map(|(constructor, _)| (family.clone(), constructor))
                        }
                        _ => None,
                    };
                    let mut symbolic_arguments: Option<Vec<SymbolicValue>> = None;
                    let mut scope = base.clone();
                    let mut support_factors = Vec::new();
                    let mut values = Vec::new();
                    let mut known = true;
                    let mut condition_failed = false;
                    let mut condition_pending = false;
                    for child in children {
                        self.tick()?;
                        let child_id = child;
                        let child = self.scoped_ast(child, variables, base, reading)?;
                        condition_failed |= child.condition_failed;
                        condition_pending |= child.condition_pending;
                        scope.merge(&child.scope);
                        support_factors.push(child.support);
                        if let Some(value) = child.known_value {
                            match &mut symbolic_arguments {
                                Some(args) => args.push(SymbolicValue::Known(value)),
                                None => values.push(value),
                            }
                        } else {
                            known = false;
                            if data_constructor.is_some() {
                                let args = symbolic_arguments.get_or_insert_with(|| {
                                    std::mem::take(&mut values)
                                        .into_iter()
                                        .map(SymbolicValue::Known)
                                        .collect()
                                });
                                args.push(if let Some(value) = child.symbolic {
                                    *value
                                } else if let Some(form) = child.affine {
                                    SymbolicValue::Number(*form)
                                } else {
                                    SymbolicValue::Unsupported(
                                        self.indexes
                                            .inputs
                                            .law()
                                            .expr_type(child_id)
                                            .ok_or(internal!("constructor引数の元型がない"))?
                                            .clone(),
                                    )
                                });
                            }
                        }
                        self.tick()?;
                    }
                    let path = if known && self.is_path(id)? {
                        Some(self.path_operation(id, &values)?)
                    } else {
                        None
                    };
                    let mut support_own = Vec::new();
                    if let Some(path) = &path {
                        scope.merge(&path.scope);
                        support_own.extend(path.support.iter().cloned());
                    }
                    let support = Support::sum(support_own, support_factors);
                    if let Some(path) = &path {
                        if let Some(failure) = &path.failure {
                            let flat = support.to_flat_facts(&self.control)?;
                            self.capture_assembly_condition(
                                expression.span,
                                "Pathの端点または実引数が一致しない",
                                failure,
                                &flat,
                            );
                        }
                        condition_failed |= path.failure.is_some();
                        condition_pending |= path.value.is_none() && path.failure.is_none();
                    }
                    let partial_data = symbolic_arguments.is_some();
                    let symbolic = if let (Some((family, constructor)), Some(args)) =
                        (data_constructor, symbolic_arguments)
                    {
                        Some(SymbolicValue::Data {
                            family,
                            constructor,
                            args: std::sync::Arc::new(args),
                        })
                    } else if matches!(&expression.kind,ExprKind::Call{callee,..} if matches!(self.indexes.inputs.law().expr_type(*callee),Some(Type::Term(..))))
                    {
                        Some(self.scoped_term_value(id, variables, base, reading)?)
                    } else if matches!(&expression.kind, ExprKind::Index { .. }) && !known {
                        if let ExprKind::Index {
                            base: input, index, ..
                        } = &expression.kind
                        {
                            match self.symbolic_source(*input, variables, base, reading)? {
                                super::term::affine::Value::Tuple(ref v) => Some(
                                    v.get(*index)
                                        .ok_or(internal!("Term結果のTuple位置が違う"))?
                                        .clone(),
                                ),
                                _ => None,
                            }
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    let known_value = if let Some(path) = &path {
                        path.value.clone()
                    } else if partial_data {
                        // 子の未確定は既に分かっている。入れ子のpayloadを再走査しない。
                        None
                    } else if let Some(v) = &symbolic {
                        v.known(&self.control)?
                    } else if known {
                        self.composite_value(id, &values)?
                    } else {
                        None
                    };
                    if known
                        && known_value.is_none()
                        && matches!(&expression.kind, ExprKind::Call { callee, .. } if matches!(self.indexes.inputs.law().expr_type(*callee), Some(Type::Map(..))))
                    {
                        if self.fixed_assembly_read() {
                            let [table, argument] = values.as_slice() else {
                                return Err(internal!("Map適用の実引数数が違う").into());
                            };
                            let flat = support.to_flat_facts(&self.control)?;
                            self.capture_assembly_condition(
                                expression.span,
                                "Mapの実引数が定義域にない",
                                &(table.clone(), argument.clone()),
                                &flat,
                            );
                        }
                        condition_failed = true;
                    }
                    let affine = symbolic
                        .as_ref()
                        .map(|v| v.number(&self.control))
                        .transpose()?
                        .flatten()
                        .map(Box::new);
                    let scalar_scope = known_value.as_ref().map(|_| scope.clone());
                    SourceValue {
                        condition_failed,
                        condition_pending,
                        symbolic: symbolic.map(Box::new),
                        comparison: None,
                        affine,
                        scope,
                        support,
                        known_value,
                        scalar_scope,
                    }
                }
                _ => {
                    return Err(ValidationFailure::UnsupportedExpression {
                        location: Location::Law {
                            span: expression.span,
                        },
                        feature: format!("式形 {:?}", expression.kind),
                    });
                }
            };
            if result.condition_failed {
                result.known_value = None;
                result.symbolic = None;
                result.comparison = None;
                result.affine = None;
                result.scalar_scope = None;
                return Ok(result);
            }
            if result.symbolic.is_none() && result.known_value.is_none() {
                use super::term::affine::{Value, operation};
                let ty = self
                    .indexes
                    .inputs
                    .law()
                    .expr_type(id)
                    .ok_or(internal!("記号成分の元型がない"))?;
                let symbolic = match &expression.kind {
                    ExprKind::Tuple(items) => Some(Value::Tuple(
                        items
                            .iter()
                            .map(|i| self.symbolic_source(*i, variables, base, reading))
                            .collect::<Result<_, _>>()?,
                    )),
                    ExprKind::ListLit { items, .. } => {
                        let Type::List(element) = ty else {
                            return Err(internal!("部分Listの元型が違う").into());
                        };
                        Some(Value::List {
                            element: (**element).clone(),
                            items: items
                                .iter()
                                .map(|i| self.symbolic_source(*i, variables, base, reading))
                                .collect::<Result<_, _>>()?,
                        })
                    }
                    ExprKind::SetLit { items, .. } => {
                        let Type::Set(element) = ty else {
                            return Err(internal!("部分Setの元型が違う").into());
                        };
                        Some(Value::SetLiteral {
                            element: (**element).clone(),
                            items: items
                                .iter()
                                .map(|i| self.symbolic_source(*i, variables, base, reading))
                                .collect::<Result<_, _>>()?,
                        })
                    }
                    ExprKind::Some(item) => {
                        let Type::Option(element) = ty else {
                            return Err(internal!("部分Optionの元型が違う").into());
                        };
                        Some(Value::Option {
                            element: (**element).clone(),
                            value: Some(Box::new(
                                self.symbolic_source(*item, variables, base, reading)?,
                            )),
                        })
                    }
                    ExprKind::Binary { op, lhs, rhs }
                        if matches!(ty, Type::Tuple(_))
                            && numeric::is_numeric_type(ty, &self.control)? =>
                    {
                        Some(operation(
                            *op,
                            &self.symbolic_source(*lhs, variables, base, reading)?,
                            &self.symbolic_source(*rhs, variables, base, reading)?,
                            ty,
                            self.indexes.inputs.law(),
                            expression.span,
                            &self.control,
                        )?)
                    }
                    ExprKind::Unary {
                        op: UnOp::Neg,
                        operand,
                    } if matches!(ty, Type::Tuple(_))
                        && numeric::is_numeric_type(ty, &self.control)? =>
                    {
                        Some(operation(
                            BinOp::Sub,
                            &Value::Known(numeric::zero(ty, &self.control)?),
                            &self.symbolic_source(*operand, variables, base, reading)?,
                            ty,
                            self.indexes.inputs.law(),
                            expression.span,
                            &self.control,
                        )?)
                    }
                    ExprKind::Call { args, .. } if args.len() == 1 => {
                        if let Some(name @ ("count" | "sum")) = self.builtin(id)? {
                            self.symbolic_source(args[0], variables, base, reading)?
                                .list_aggregate(
                                    name,
                                    self.indexes.inputs.law(),
                                    expression.span,
                                    &self.control,
                                )?
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(v) = symbolic {
                    result.known_value = v.known(&self.control)?;
                    result.affine = v.number(&self.control)?.map(Box::new);
                    result.symbolic = Some(Box::new(v));
                    result.scalar_scope = result.known_value.as_ref().map(|_| result.scope.clone());
                }
            }
            if result.condition_pending {
                // 元の部分成分は所属検査に残し、構成未確定の通常値・数値判断は作らない。
                result.known_value = None;
                result.comparison = None;
                result.affine = None;
                result.scalar_scope = None;
                return Ok(result);
            }
            if result.affine.is_none()
                && let Some(value) = &result.known_value
            {
                result.affine = super::affine::constant(value, &self.control)?.map(Box::new);
            }
            self.tick()?;
            Ok(result)
        })
    }
    fn scoped_binary(
        &self,
        id: usize,
        variables: &BTreeMap<String, SourceValue>,
        base: &Scope,
        reading: &str,
    ) -> Result<SourceValue, ValidationFailure> {
        let expression = &self.indexes.inputs.law().program().nodes[id];
        let ExprKind::Binary { op, lhs, rhs } = &expression.kind else {
            unreachable!()
        };
        let mut result = {
            if !supports_binary(
                *op,
                self.indexes
                    .inputs
                    .law()
                    .expr_type(*lhs)
                    .ok_or(internal!("二項元式の型がない"))?,
                self.indexes.inputs.law(),
                &self.control,
            )? {
                return Err(ValidationFailure::UnsupportedExpression {
                    location: Location::Law {
                        span: expression.span,
                    },
                    feature: "対応済み Z/Bool 二項演算以外".into(),
                });
            }
            let SourceValue {
                condition_failed: left_failed,
                condition_pending: left_pending,
                mut scope,
                known_value: left,
                affine: left_affine,
                mut support,
                ..
            } = self.scoped_ast(*lhs, variables, base, reading)?;
            if self.fixed_assembly_read() && matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
                let decisive = match (op, left.as_ref()) {
                    (BinOp::And, Some(Scalar::Bool(false))) => Some(false),
                    (BinOp::Or, Some(Scalar::Bool(true)))
                    | (BinOp::Implies, Some(Scalar::Bool(false))) => Some(true),
                    _ => None,
                };
                if left.is_none() || left_failed || left_pending || decisive.is_some() {
                    let mut known_value = decisive.map(Scalar::Bool);
                    let mut condition_pending = left_pending;
                    if left.is_none() && !left_failed && !left_pending {
                        let right = || self.scoped_ast(*rhs, variables, base, reading);
                        if let Some(probe) = self.probe_fixed_assembly(right)? {
                            let value = partial_binary(
                                *op,
                                None,
                                probe.value.known_value.as_ref(),
                                self.indexes.inputs.law(),
                                expression.span,
                                &self.control,
                            )?;
                            if value.is_some() {
                                let actual = self.retain_assembly_probe(*rhs, probe)?;
                                scope.merge(&actual.scope);
                                support = Support::sum(vec![], [support, actual.support]);
                                known_value = value;
                            }
                        } else {
                            condition_pending = true;
                        }
                    }
                    return Ok(SourceValue {
                        condition_failed: left_failed,
                        condition_pending,
                        symbolic: None,
                        comparison: None,
                        affine: None,
                        scalar_scope: known_value.as_ref().map(|_| scope.clone()),
                        known_value,
                        scope,
                        support,
                    });
                }
            }
            let right = self.scoped_ast(*rhs, variables, base, reading)?;
            scope.merge(&right.scope);
            let support = Support::sum(vec![], [support, right.support]);
            let affine = super::affine::binary(
                *op,
                left_affine.as_deref(),
                right.affine.as_deref(),
                &self.control,
            )?
            .map(Box::new);
            let ordered_q = matches!(op, BinOp::Le | BinOp::Ge)
                && self.state.finite_domain_reads.borrow().is_some()
                && self.indexes.inputs.law().expr_type(*lhs) == Some(&Type::Q);
            let comparison = if matches!(op, BinOp::Eq | BinOp::Ne) || ordered_q {
                left_affine
                    .as_deref()
                    .zip(right.affine.as_deref())
                    .map(|(left, right)| {
                        Box::new(AffinePredicate {
                            expression: id,
                            op: *op,
                            left: left.clone(),
                            right: right.clone(),
                            bound_axes: Vec::new(),
                        })
                    })
            } else {
                None
            };
            let known_value = partial_binary(
                *op,
                left.as_ref(),
                right.known_value.as_ref(),
                self.indexes.inputs.law(),
                expression.span,
                &self.control,
            )?;
            let known_value = match known_value {
                Some(value) => Some(value),
                None if is_comparison(*op) => super::affine::comparison(
                    *op,
                    left_affine.as_deref(),
                    right.affine.as_deref(),
                    &self.control,
                )?
                .map(|(value, _)| value),
                None => affine
                    .as_ref()
                    .map(|form| form.value(&self.control))
                    .transpose()?
                    .flatten(),
            };
            let scalar_scope = known_value.as_ref().map(|_| scope.clone());
            SourceValue {
                condition_failed: left_failed
                    || match (op, left.as_ref()) {
                        (BinOp::And | BinOp::Implies, Some(Scalar::Bool(false)))
                        | (BinOp::Or, Some(Scalar::Bool(true))) => false,
                        _ => right.condition_failed,
                    },
                condition_pending: left_pending
                    || match (op, left.as_ref()) {
                        (BinOp::And | BinOp::Implies, Some(Scalar::Bool(false)))
                        | (BinOp::Or, Some(Scalar::Bool(true))) => false,
                        _ => right.condition_pending,
                    },
                symbolic: None,
                comparison,
                affine,
                scope,
                known_value,
                support,
                scalar_scope,
            }
        };
        let law = self.indexes.inputs.law();
        let ty = law.expr_type(*lhs).ok_or(internal!("二項元型がない"))?;
        if result.known_value.is_none()
            && matches!(op, BinOp::Eq | BinOp::Ne)
            && matches!(ty, Type::Tuple(_))
            && numeric::is_numeric_type(ty, &self.control)?
        {
            if let Some((value, _)) = self.tuple_affine_comparison(
                *op,
                &self.symbolic_source(*lhs, variables, base, reading)?,
                &self.symbolic_source(*rhs, variables, base, reading)?,
                ty,
                expression.span,
            )? {
                result.known_value = Some(value);
                result.scalar_scope = Some(result.scope.clone());
            }
        }
        if result.known_value.is_none()
            && matches!(op, BinOp::Eq | BinOp::Ne)
            && matches!(ty, Type::Option(_) | Type::Tuple(_) | Type::List(_))
        {
            if let Some(equal) = super::term::affine::pointwise_equal(
                &self.symbolic_source(*lhs, variables, base, reading)?,
                &self.symbolic_source(*rhs, variables, base, reading)?,
                law,
                &self.control,
            )? {
                result.known_value = Some(Scalar::Bool(equal == (*op == BinOp::Eq)));
                result.scalar_scope = Some(result.scope.clone());
            }
        }
        Ok(result)
    }
    fn with_finite_domain_reads<T>(
        &self,
        output: &mut Vec<(Quantifier, Vec<Scalar>)>,
        read: impl FnOnce() -> Result<T, ValidationFailure>,
    ) -> Result<T, ValidationFailure> {
        let capture = self.state.finite_domain_reads.scoped(Some(Vec::new()));
        let result = read();
        output.extend(
            capture
                .restore()
                .ok_or(internal!("有限域の読取り記録がない"))?,
        );
        result
    }

    fn scoped_quantifier_domain(
        &self,
        spec: &quantifier::Spec<'_>,
        variables: &BTreeMap<String, SourceValue>,
        base: &Scope,
        reading: &str,
    ) -> Result<(SourceValue, Option<Vec<Scalar>>), ValidationFailure> {
        let result = if let Some(domain) = spec.domain {
            let input = self.scoped_ast(domain, variables, base, reading)?;
            let members = match &input.known_value {
                Some(Scalar::List { items, .. } | Scalar::Set { items, .. }) => {
                    let value = data::set(spec.element.clone(), items, &self.control)?;
                    let Scalar::Set { items, .. } = &value else {
                        unreachable!()
                    };
                    Some(items.clone())
                }
                None => None,
                _ => return Err(internal!("量化域がList/Setでない").into()),
            };
            (input, members)
        } else {
            let enumeration = self.owned_type_values(&spec, variables, reading, &mut |_, _| {})?;
            let mut scope = base.clone();
            scope.merge(&enumeration.scope);
            (
                SourceValue {
                    condition_failed: false,
                    condition_pending: false,
                    symbolic: None,
                    comparison: None,
                    affine: None,
                    scope,
                    known_value: None,
                    support: Support::sum(enumeration.support, []),
                    scalar_scope: None,
                },
                enumeration.values,
            )
        };
        Ok(result)
    }
    fn scoped_quantified(
        &self,
        id: usize,
        variables: &BTreeMap<String, SourceValue>,
        base: &Scope,
        reading: &str,
    ) -> Result<SourceValue, ValidationFailure> {
        self.note_assembly_quantifier(id)?;
        let mut result = {
            if let Some(value) =
                self.universal_quantifier_source_value(id, variables, base, reading)?
            {
                let tracing = self.state.assembly_domains.borrow().is_some();
                if tracing {
                    use archsig_input::law::ast::{QuantDomain, QuantSplit};
                    let law = self.indexes.inputs.law();
                    let descriptors = value
                        .scope
                        .quantifiers
                        .iter()
                        .map(|q| (q.occurrence, q))
                        .collect::<BTreeMap<_, _>>();
                    let mut at = id;
                    while let ExprKind::Quant {
                        var,
                        split:
                            QuantSplit::Fixed {
                                domain: QuantDomain::Type(_),
                                body,
                            },
                        ..
                    } = &law.exprs()[at].kind
                    {
                        self.tick()?;
                        if let Some(descriptor) = descriptors.get(&var.span) {
                            self.capture_assembly_domain(descriptor, Some(&value), None, true)?;
                        }
                        at = *body;
                    }
                }
                return Ok(value);
            }
            let spec = quantifier::spec(self.indexes.inputs.law(), id, &self.control)?;
            let descriptor = spec.descriptor(None, self.state.scoped_context.get());
            let (input, members) =
                match self.scoped_quantifier_domain(&spec, variables, base, reading) {
                    Ok(domain) => domain,
                    Err(error) => {
                        if self.fixed_assembly_read()
                            && matches!(error, ValidationFailure::UnsupportedExpression { .. })
                        {
                            self.capture_assembly_domain(&descriptor, None, None, false)?;
                        }
                        return Err(error);
                    }
                };
            // 親/lexical値が既に持つ出現はその由来順を保つ。
            // このdomain式で新たに現れる量化は自身より後に置く。
            let mut inherited = base.clone();
            for value in variables.values() {
                self.tick()?;
                inherited.merge_quantifiers(&value.scope);
            }
            let mut scope = input.scope.clone();
            scope.quantifiers.retain(|q| {
                inherited
                    .quantifiers
                    .iter()
                    .any(|old| old.occurrence == q.occurrence)
            });
            scope.add_quantifier(descriptor.clone());
            scope.merge_quantifiers(&input.scope);
            self.capture_assembly_domain(&descriptor, Some(&input), members.as_deref(), false)?;
            let Some(items) = members else {
                return Ok(SourceValue {
                    condition_failed: input.condition_failed,
                    condition_pending: input.condition_pending || self.fixed_assembly_read(),
                    symbolic: None,
                    comparison: None,
                    affine: None,
                    scope,
                    known_value: None,
                    support: input.support,
                    scalar_scope: None,
                });
            };
            if let Some(domains) = self.state.finite_domain_reads.borrow_mut().as_mut() {
                domains.push((descriptor, items.clone()));
            }
            if let Some(frame) = self
                .state
                .evaluation_capture
                .borrow_mut()
                .as_mut()
                .and_then(|capture| capture.stack.last_mut())
            {
                frame.finite_bindings = Some(items.clone());
            }
            let mut condition_failed = input.condition_failed;
            let mut condition_pending = input.condition_pending;
            let mut support_factors = vec![input.support.clone()];
            let mut values = Vec::new();
            for (index, item) in items.into_iter().enumerate() {
                self.tick()?;
                let mut local = self.copy_variables(variables)?;
                for value in local.values_mut() {
                    value.scope.merge(&scope);
                }
                if local
                    .insert(
                        spec.name.into(),
                        SourceValue {
                            condition_failed: false,
                            condition_pending: false,
                            symbolic: None,
                            comparison: None,
                            affine: None,
                            scope: scope.clone(),
                            known_value: Some(item.clone()),
                            support: input.support.clone(),
                            scalar_scope: Some(scope.clone()),
                        },
                    )
                    .is_some()
                {
                    return Err(internal!("量化binderが重複する").into());
                }
                let body = self.in_assembly_occurrence(id, Some(index), || {
                    self.scoped_ast_at(spec.body, &local, &scope, reading, None)
                })?;
                condition_failed |= body.condition_failed;
                condition_pending |= body.condition_pending;
                scope.merge(&body.scope);
                support_factors.push(body.support);
                values.push(match body.known_value {
                    Some(Scalar::Bool(value)) => Some(value),
                    None => None,
                    _ => return Err(internal!("量化本体がBoolでない").into()),
                });
                self.tick()?;
            }
            let support = Support::sum(vec![], support_factors);
            let known_value =
                quantifier::reduce(spec.kind, &values, &self.control)?.map(Scalar::Bool);
            SourceValue {
                condition_failed,
                condition_pending,
                symbolic: None,
                comparison: None,
                affine: None,
                scalar_scope: known_value.as_ref().map(|_| scope.clone()),
                scope,
                known_value,
                support,
            }
        };
        if result.condition_failed || result.condition_pending {
            result.known_value = None;
            result.scalar_scope = None;
        }
        if result.affine.is_none()
            && let Some(value) = &result.known_value
        {
            result.affine = super::affine::constant(value, &self.control)?.map(Box::new);
        }
        self.tick()?;
        Ok(result)
    }
    fn scoped_field(
        &self,
        base: SourceValue,
        name: &archsig_common::names::QualifiedName,
        request_base: &Scope,
        reading: &str,
        span: (usize, usize),
    ) -> Result<SourceValue, ValidationFailure> {
        if base.condition_failed || base.condition_pending {
            return Ok(base);
        }
        let SourceValue {
            mut scope,
            known_value,
            mut support,
            ..
        } = base;
        if known_value.is_none() {
            if self.state.unresolved_read_positions.get().is_some() {
                self.state.unresolved_read_positions.set(Some(true));
            }
            // 元ownerが未確定な解析では値も支持Atomも追加しない。
            // 実導出がownerのMissingを保持し、整合する有限参照補完ごとに
            // このfieldを読み直すための未確定な解析結果を返す。
            return Ok(SourceValue {
                condition_failed: false,
                condition_pending: false,
                symbolic: None,
                comparison: None,
                affine: None,
                known_value: None,
                scalar_scope: None,
                scope,
                support,
            });
        }
        let Some(Scalar::Subject {
            snapshot,
            subject,
            entity,
        }) = known_value.as_ref()
        else {
            return Err(internal!("範囲検査のfield ownerがRef以外").into());
        };
        let (snapshot, subject, entity) = (snapshot.clone(), subject.clone(), entity.clone());
        let owner = self.indexes.subject(&snapshot, &subject)?;
        if owner.ty != entity {
            return Err(internal!("範囲検査のfield owner型不一致").into());
        }
        if name.owner() != Some(entity.as_str()) {
            return Err(internal!("範囲検査のfield owner型不一致").into());
        }
        let field = self.indexes.field(&self.state, &snapshot, &subject, name)?;
        let position = Fact::from(archsig_input::archmap::FactData {
            snapshot: snapshot.clone(),
            subject: subject.clone(),
            field: Some(field.name.clone()),
            atom: None,
        });
        if let Some(form) = self.indexes.affine_valuation.get(&position) {
            scope.assignments = true;
            let known_value = form.value(&self.control)?;
            return Ok(SourceValue {
                condition_failed: false,
                condition_pending: false,
                symbolic: None,
                comparison: None,
                scalar_scope: known_value.as_ref().map(|_| scope.clone()),
                scope,
                known_value,
                affine: Some(Box::new(form.clone())),
                support,
            });
        }
        let transported = self.object_field_value(&position)?;
        let repaired = self.state.architecture_value(&position);
        let assigned = self
            .indexes
            .primitive_valuation
            .as_ref()
            .and_then(|values| values.get(&position));
        let (known_value, scalar_scope) = if assigned.is_none() && repaired.is_some() {
            let (_, value) = repaired.ok_or(internal!("修復slot値がない"))?;
            if let Some(source_support) = self.state.architecture_support(&position) {
                support = Support::sum(vec![], [support, source_support.clone()]);
            }
            self.state.merge_architecture_scope(&mut scope);
            (Some(value), self.state.architecture_scalar_scope(&position))
        } else if let Some(value) = assigned {
            let owner_scope = self.indexes.scope(owner, reading, None)?;
            scope.merge(&owner_scope);
            scope.assignments |= self.primitive_values_vary();
            let mut scalar_scope = request_base.clone();
            scalar_scope.merge(&owner_scope);
            scalar_scope.assignments |= self.primitive_values_vary();
            // 同じslotの元Atomがあっても、別の候補値の観測証拠に使わない。
            let value = if self.indexes.valuation_domain == indexes::ValuationDomain::Input {
                self.project_object_field(&position, value)?
                    .unwrap_or_else(|| value.clone())
            } else {
                value.clone()
            };
            support = Support::sum(vec![position], [support]);
            (Some(value), Some(scalar_scope))
        } else if let Some((value, fact)) = transported {
            let Slot::Known { origin, .. } = &field.slot else {
                return Err(internal!("輸送値の原始slotがない").into());
            };
            let owner_scope = self.indexes.scope(owner, reading, Some(origin))?;
            scope.merge(&owner_scope);
            let mut scalar_scope = request_base.clone();
            scalar_scope.merge(&owner_scope);
            support = Support::sum(vec![fact], [support]);
            (Some(value), Some(scalar_scope))
        } else {
            match &field.slot {
                Slot::Known { atom, origin, .. } => {
                    let owner_scope = self.indexes.scope(owner, reading, Some(origin))?;
                    scope.merge(&owner_scope);
                    let mut scalar_scope = request_base.clone();
                    scalar_scope.merge(&owner_scope);
                    let atom_fact = Fact::from(archsig_input::archmap::FactData {
                        snapshot: snapshot.clone(),
                        subject: subject.clone(),
                        field: Some(field.name.clone()),
                        atom: Some(atom.clone()),
                    });
                    support = Support::sum(vec![atom_fact], [support]);
                    (
                        Some(
                            self.indexes
                                .observed_scalar(field, &self.control)?
                                .ok_or_else(|| ValidationFailure::UnsupportedExpression {
                                    location: Location::Law { span },
                                    feature: "Z/Bool/Ref 以外の原始値読取り".into(),
                                })?,
                        ),
                        Some(scalar_scope),
                    )
                }
                Slot::Missing => {
                    let owner_scope = self.indexes.scope(owner, reading, None)?;
                    scope.merge(&owner_scope);
                    scope.completions = true;
                    let numeric_assigned = self.universal_missing_value(
                        &Fact::from(archsig_input::archmap::FactData {
                            snapshot: snapshot.clone(),
                            subject: subject.clone(),
                            field: Some(field.name.clone()),
                            atom: None,
                        }),
                        &field.ty,
                    )?;
                    let assigned = self
                        .state
                        .completion_values
                        .borrow()
                        .iter()
                        .find(|(fact, _, _)| {
                            fact.snapshot == snapshot
                                && fact.subject == subject
                                && fact.field.as_deref() == Some(field.name.as_str())
                        })
                        .map(|(_, _, value)| value.clone());
                    if let Some(assigned) = numeric_assigned {
                        let mut scalar_scope = request_base.clone();
                        scalar_scope.merge(&owner_scope);
                        scalar_scope.completions = true;
                        (Some(assigned), Some(scalar_scope))
                    } else if let Some(assigned) = assigned {
                        if assigned.ty() != field.ty.erase() {
                            return Err(internal!("補完slotの元有限型が違う").into());
                        }
                        let mut scalar_scope = request_base.clone();
                        scalar_scope.merge(&owner_scope);
                        scalar_scope.completions = true;
                        (Some(assigned), Some(scalar_scope))
                    } else {
                        (None, None)
                    }
                }
            }
        };
        let fact = Fact::from(archsig_input::archmap::FactData {
            snapshot,
            subject,
            field: Some(field.name.clone()),
            atom: None,
        });
        let affine = if let Some(value) = &known_value {
            super::affine::constant(value, &self.control)?
        } else {
            super::affine::missing(&field.ty, &fact, &self.control)?
        }
        .map(Box::new);
        let symbolic = if known_value.is_none()
            && matches!(field.ty, Type::Tuple(_))
            && numeric::is_numeric_type(&field.ty, &self.control)?
        {
            Some(Box::new(super::term::affine::Value::missing(
                &field.ty,
                &fact,
                &[],
                &self.control,
            )?))
        } else {
            None
        };
        Ok(SourceValue {
            condition_failed: false,
            condition_pending: false,
            symbolic,
            comparison: None,
            affine,
            scope,
            known_value,
            support,
            scalar_scope,
        })
    }
    // 変換の Scope は元 Source と実束縛から再構成し、中間 node の自己申告を使わない。
    fn transform_scope(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<Scope, ValidationFailure> {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            self.tick()?;
            let Some(Payload::Transform {
                operation,
                operands,
                bindings,
            }) = &node.payload
            else {
                return Err(internal!("Bool 固定変換でない").into());
            };
            if *operation == TransformOp::Difference {
                return Ok(self
                    .affine_difference_analysis(graph, node, limit)?
                    .analysis
                    .scope);
            }
            if node.ty != NodeType::Expression(Type::Bool)
                || !matches!(&node.rule, Rule::Construction("expression"))
                || operands.len() != operation.arity()
                || !node.support.is_empty(&self.control)?
                || !node.evidence.is_empty()
                || !node.reasons.is_empty()
                || node.judgment.is_some()
            {
                return Err(internal!("Bool 固定変換の型・構成条件が違う").into());
            }
            let mut arguments = Vec::new();
            let mut scope = Scope::default();
            for &reference in operands {
                self.tick()?;
                if reference.0 >= limit {
                    return Err(internal!("Bool 変換の operand が既出でない").into());
                }
                graph.expect(reference, &NodeType::Expression(Type::Bool))?;
                if self.expression_bindings(graph, reference)? != bindings {
                    return Err(internal!("Bool 変換の元 operand 束縛が違う").into());
                }
                let operand = graph.get(reference)?;
                let original_scope = match &operand.payload {
                    Some(Payload::Expression {
                        location: Location::Law { span },
                        bindings,
                        ..
                    }) => {
                        self.validate_at(graph, operand, reference.0)?;
                        let mut scope = self.source_scope(graph, *span, bindings)?;
                        if !scope.quantifiers.is_empty() {
                            let id = *self
                                .indexes
                                .inputs
                                .law()
                                .program()
                                .expressions
                                .get(span)
                                .ok_or(internal!("変換元量化ASTがない"))?;
                            let actual = self.actual_evaluation(graph, id, bindings)?;
                            scope.merge_quantifiers(&graph.get(actual)?.scope);
                        }
                        scope
                    }
                    Some(Payload::Transform { .. }) => {
                        self.transform_scope(graph, operand, reference.0)?
                    }
                    _ => return Err(internal!("Bool 変換が元式・固定変換以外に依存する").into()),
                };
                scope.merge(&original_scope);
                arguments.push(reference);
                self.tick()?;
            }
            for binding in bindings {
                self.tick()?;
                if binding.value.0 >= limit {
                    return Err(internal!("Bool 変換の束縛が既出でない").into());
                }
                graph.expect(binding.value, &NodeType::Value(binding.ty.clone()))?;
                arguments.push(binding.value);
                self.tick()?;
            }
            if node.arguments != arguments || node.scope != scope {
                return Err(internal!("Bool 変換の依存・範囲が元式と違う").into());
            }
            self.tick()?;
            Ok(scope)
        })
    }
    fn transform_operands<'g>(
        &self,
        graph: &'g Graph,
        expression: NodeRef,
        operation: TransformOp,
        bindings: &[Binding],
    ) -> Result<&'g [NodeRef], ValidationFailure> {
        self.tick()?;
        let Some(Payload::Transform {
            operation: actual,
            operands,
            bindings: actual_bindings,
        }) = &graph.get(expression)?.payload
        else {
            return Err(internal!("含意の native Bool 変換がない").into());
        };
        if *actual != operation
            || operands.len() != operation.arity()
            || actual_bindings != bindings
        {
            return Err(internal!("含意の変換・束縛が元 Law と違う").into());
        }
        self.tick()?;
        Ok(operands)
    }
    // 未知 guard を false にせず、元 guard/body の再検査済み値から含意を確認する。
    fn conditional_value(
        &self,
        graph: &Graph,
        instance: NodeRef,
        expression: NodeRef,
    ) -> Result<Option<bool>, ValidationFailure> {
        self.tick()?;
        let (body, guard) = self.application_at(graph, instance)?;
        let guard = guard.ok_or(internal!("省略 guard に含意変換を作っている"))?;
        let (body_expression, bindings, body_value) = self.evaluation(graph, body)?;
        let (guard_expression, _, guard_value) = self.evaluation(graph, guard)?;
        let guard_value = graph.boolean(guard_value)?;
        if guard_value == Some(true) {
            return Err(internal!("既知 true guard の適用は元 body を評価する").into());
        }
        self.transform_scope(graph, graph.get(expression)?, expression.0)?;
        let violation = self.transform_operands(graph, expression, TransformOp::Not, bindings)?[0];
        let conjunction = self.transform_operands(graph, violation, TransformOp::And, bindings)?;
        if conjunction[0] != guard_expression {
            return Err(internal!("含意の guard が元出現と違う").into());
        }
        let negated_body =
            self.transform_operands(graph, conjunction[1], TransformOp::Not, bindings)?;
        if negated_body != [body_expression] {
            return Err(internal!("含意の body が元出現と違う").into());
        }
        let value = conditional_bool(guard_value, graph.boolean(body_value)?);
        self.tick()?;
        Ok(value)
    }
    fn expression_span(&self, graph: &Graph, r: NodeRef) -> Result<(usize, usize), InternalError> {
        match &graph.get(r)?.payload {
            Some(
                Payload::Expression {
                    location: Location::Law { span },
                    ..
                }
                | Payload::CompletionSeed {
                    location: Location::Law { span },
                    ..
                },
            ) => Ok(*span),
            _ => Err(internal!("元式 span がない")),
        }
    }
    fn expression_bindings<'g>(
        &self,
        graph: &'g Graph,
        r: NodeRef,
    ) -> Result<&'g [Binding], InternalError> {
        match &graph.get(r)?.payload {
            Some(
                Payload::Expression { bindings, .. }
                | Payload::CompletionSeed { bindings, .. }
                | Payload::Transform { bindings, .. }
                | Payload::ParameterizedTransform { bindings, .. },
            ) => Ok(bindings),
            _ => Err(internal!("式束縛がない")),
        }
    }
    fn evaluation<'g>(
        &self,
        graph: &'g Graph,
        r: NodeRef,
    ) -> Result<(NodeRef, &'g [Binding], Option<NodeRef>), InternalError> {
        match &graph.get(r)?.payload {
            Some(Payload::Evaluation {
                expression,
                bindings,
                value,
                ..
            }) => Ok((*expression, bindings, *value)),
            _ => Err(internal!("Evaluation でない")),
        }
    }
    fn check_name(
        &self,
        graph: &Graph,
        span: (usize, usize),
        bindings: &[Binding],
        name: &str,
        value: Option<NodeRef>,
        children: &[Option<NodeRef>],
    ) -> Result<(), ValidationFailure> {
        self.tick()?;
        if let Some((input, expected)) = self.iteration_argument(graph, span, name, bindings)? {
            if children.len() != 1
                || children[0] != self.evaluation(graph, input)?.2
                || value.map(|r| graph.scalar(r)).transpose()? != Some(&expected)
                || value.is_none_or(|r| graph.get(r).map_or(true, |node| node.arguments != [input]))
            {
                return Err(internal!("反復binder値・元位置/要素・domain辺が違う").into());
            }
        } else if let Some((input, expected)) =
            self.pattern_argument(graph, span, name, bindings)?
        {
            if children.len() != 1
                || children[0] != self.evaluation(graph, input)?.2
                || value.map(|r| graph.scalar(r)).transpose()? != Some(&expected)
                || value.is_none_or(|r| graph.get(r).map_or(true, |n| n.arguments != [input]))
            {
                return Err(internal!("pattern binderの元path・値・実scrutinee辺が違う").into());
            }
        } else if let Some(input) = self.lexical_argument(graph, span, name, bindings)? {
            if children.len() != 1
                || value != self.evaluation(graph, input)?.2
                || value != children[0]
            {
                return Err(internal!("lexical 名が実右辺の値を参照していない").into());
            }
        } else if let Some(argument) = self.call_parameter(graph, name)? {
            if children.len() != 1
                || value != self.evaluation(graph, argument)?.2
                || value != children[0]
            {
                return Err(internal!("callee parameterが実引数値を保持しない").into());
            }
        } else {
            self.check_parameter(graph, bindings, name, value)?;
        }
        self.tick()?;
        Ok(())
    }
    fn check_parameter(
        &self,
        graph: &Graph,
        bindings: &[Binding],
        name: &str,
        value: Option<NodeRef>,
    ) -> Result<(), ValidationFailure> {
        let mut binding = None;
        for b in bindings {
            self.tick()?;
            if b.name == name {
                binding = Some(b);
            }
            self.tick()?;
        }
        let b = binding.ok_or(internal!("元 parameter 束縛がない"))?;
        graph.expect(b.value, &NodeType::Value(b.ty.clone()))?;
        if value != Some(b.value) {
            return Err(internal!("parameter の値 Ref 不一致").into());
        }
        Ok(())
    }
    fn check_field(
        &self,
        graph: &Graph,
        expression: NodeRef,
        base: Option<NodeRef>,
        name: &str,
        value: Option<NodeRef>,
    ) -> Result<(), ValidationFailure> {
        let span = self.expression_span(graph, expression)?;
        let chained = self.dotted_prefix(span)?.is_some_and(|(id, count)| {
            count > 1 && matches!(&self.indexes.inputs.law().exprs()[id].kind, ExprKind::Dotted(parts) if parts.len() > 2)
        });
        let base = base.ok_or(internal!("field の base が未確定"))?;
        let Scalar::Subject {
            snapshot,
            subject,
            entity,
        } = graph.scalar(base)?
        else {
            return Err(internal!("field の base 型不一致").into());
        };
        let field =
            self.indexes
                .field(&self.state, snapshot, subject, &format!("{entity}.{name}"))?;
        let fact = Fact::from(archsig_input::archmap::FactData {
            snapshot: snapshot.clone(),
            subject: subject.clone(),
            field: Some(field.name.clone()),
            atom: None,
        });
        if let Some(assigned) = self.state.architecture_value_reference(&fact) {
            if value != Some(assigned) {
                return Err(internal!("field評価が修復Architectureの値を読まない").into());
            }
            self.validate_at(graph, graph.get(assigned)?, assigned.0)?;
            return Ok(());
        }
        if let Some((expected, fact)) = self.object_field_value(&fact)? {
            let actual = value.ok_or(internal!("対象fieldの評価値がない"))?;
            let node = graph.get(actual)?;
            if graph.scalar(actual)? != &expected
                || !node.support.matches_flat(&[fact], &self.control)?
                || if chained {
                    node.arguments != [base, expression]
                        || !matches!(&node.rule,Rule::Input{kind:"law",location:Location::Law{span:at}} if *at==span)
                } else {
                    node.arguments != [base] || node.rule != Rule::Construction("object_field")
                }
            {
                return Err(internal!("対象fieldが元の参照輸送・出現を読まない").into());
            }
            self.validate_at(graph, node, actual.0)?;
            return Ok(());
        }
        match (&field.slot, value) {
            (Slot::Missing, Some(actual)) => {
                let fact = Fact::from(archsig_input::archmap::FactData {
                    snapshot: snapshot.clone(),
                    subject: subject.clone(),
                    field: Some(field.name.clone()),
                    atom: None,
                });
                let assigned = self
                    .completion_slot(graph, &fact)?
                    .ok_or(internal!("元slotの補完代入がない"))?;
                let node = graph.get(actual)?;
                if node.arguments.len() != 3
                    || node.arguments[0] != expression
                    || node.arguments[1] != base
                    || node.arguments[2] != assigned
                    || graph.scalar(actual)? != graph.scalar(assigned)?
                    || graph.context_at(actual.0) != self.current_context(graph)
                {
                    return Err(internal!("field値が元補完producerと違う").into());
                }
                self.validate_at(graph, node, actual.0)?;
                Ok(())
            }
            (Slot::Missing, None) => Ok(()),
            (Slot::Known { .. }, Some(actual))
                if self.indexes.observed_scalar(field, &self.control)?.as_ref()
                    == Some(graph.scalar(actual)?)
                    && if chained {
                        graph.get(actual)?.arguments == [base, expression]
                            && matches!(&graph.get(actual)?.rule, Rule::Input {
                            kind: "law",
                            location: Location::Law { span: actual_span },
                        } if *actual_span == span)
                    } else {
                        graph.get(actual)?.arguments == [base]
                    } =>
            {
                Ok(())
            }
            _ => Err(internal!("field の元 slot と導出値が合わない").into()),
        }
    }
    fn recheck_evaluation(&self, graph: &Graph, root: NodeRef) -> Result<(), ValidationFailure> {
        self.validation_graph_session(graph, || {
            self.tick()?;
            let key = (graph.context_at(root.0), root.0);
            if !self.field_read_collecting() && self.results.cache.borrow().rechecked.contains(&key)
            {
                return Ok(());
            }
            self.recheck_evaluation_uncached(graph, root)?;
            self.results.cache.borrow_mut().rechecked.insert(key);
            Ok(())
        })
    }
    fn recheck_evaluation_uncached(
        &self,
        graph: &Graph,
        root: NodeRef,
    ) -> Result<(), ValidationFailure> {
        let mut pending = vec![root];
        let mut checked = Vec::new();
        while let Some(reference) = pending.pop() {
            self.tick()?;
            let key = (graph.context_at(reference.0), reference.0);
            if !self.field_read_collecting() && self.results.cache.borrow().rechecked.contains(&key)
            {
                continue;
            }
            checked.push(key);
            let node = graph.get(reference)?;
            // aggregate の適用検査へ入る前に、子・適用依存が既出であることを確かめる。
            for argument in &node.arguments {
                self.tick()?;
                if argument.0 >= reference.0 {
                    return Err(internal!("再検査する評価の引数が既出でない").into());
                }
                self.tick()?;
            }
            let Some(Payload::Evaluation {
                expression,
                bindings,
                parts,
                value,
                ..
            }) = &node.payload
            else {
                return Err(internal!("再検査対象が Evaluation でない").into());
            };
            // Bool Scalar は子 Evaluation を使う。値の再検査へ入る前に payload の
            // 全ての計算辺も既出と確認し、未来の Scalar を経由する循環を拒否する。
            for dependency in std::iter::once(*expression)
                .chain(*value)
                .chain(bindings.iter().map(|binding| binding.value))
            {
                self.tick()?;
                if dependency.0 >= reference.0 {
                    return Err(internal!("再検査する評価 payload の参照が既出でない").into());
                }
                graph.get(dependency)?;
                self.tick()?;
            }
            for part in parts {
                self.tick()?;
                for dependency in part
                    .value
                    .iter()
                    .chain(&part.residual)
                    .chain(&part.children)
                {
                    self.tick()?;
                    if dependency.0 >= reference.0 {
                        return Err(internal!("再検査する評価 part の参照が既出でない").into());
                    }
                    graph.get(*dependency)?;
                    self.tick()?;
                }
                self.tick()?;
            }
            self.validate_at(graph, node, reference.0)?;
            if matches!(
                node.rule,
                Rule::Construction("ordinary_evaluation" | "field_evaluation" | "alias_evaluation")
            ) {
                continue;
            }
            self.validate_at(graph, graph.get(*expression)?, expression.0)?;
            if super::object_reading_result::source(graph, node)?.is_some() {
                // 元viewの全体読取りは、専用検査が元対象と実bodyを再検査した。
                continue;
            }
            if self.universal_owned_evaluation(graph, reference)? {
                continue;
            }
            if let Some(Payload::Expression {
                location: Location::Law { span },
                ..
            }) = &graph.get(*expression)?.payload
                && let Some(&id) = self.indexes.inputs.law().program().expressions.get(span)
                && self.owns_call(id)?
            {
                // validate_call_evaluationが実引数・body・元所属事実まで検査済み。
                // 不適合時の支持も値と子だけへ縮めない。
                continue;
            }
            if let Some(Payload::Expression {
                location: Location::Law { span },
                ..
            }) = &graph.get(*expression)?.payload
                && let Some(&id) = self.indexes.inputs.law().program().expressions.get(span)
                && matches!(
                    self.indexes.inputs.law().exprs()[id].kind,
                    ExprKind::Family { .. }
                )
            {
                // 上のvalidate_atで元owner子とroster支持を独立検査済み。
                // blockedな所属族も非所属の既知owner Factを支持に持つため、
                // 値・子だけの支持和へ縮めない。
                continue;
            }
            if let Some(Payload::Expression {
                location: Location::Law { span },
                ..
            }) = &graph.get(*expression)?.payload
                && let Some(&id) = self.indexes.inputs.law().program().expressions.get(span)
                && let ExprKind::Quant {
                    split:
                        archsig_input::law::ast::QuantSplit::Fixed {
                            domain: archsig_input::law::ast::QuantDomain::Type(original),
                            ..
                        },
                    ..
                } = &self.indexes.inputs.law().exprs()[id].kind
                && (quantifier::has_owner(original, &self.control)?
                    || self.object_domain().is_some())
            {
                // validate_quant_evaluationが元owner・域または欠測を検査した。
                // 未知域も型の所属判断に使った支持を保持し、値/子だけへ縮めない。
                continue;
            }
            if node.arguments.first().is_some_and(|r| {
                matches!(
                    graph.get(*r).map(|n| &n.payload),
                    Ok(Some(Payload::CompletionSeed { .. }))
                )
            }) {
                continue;
            }
            if let Some(&instance) = node.arguments.first()
                && self.family_template(graph, instance)?
            {
                continue;
            }

            let mut support_factors = Vec::with_capacity(
                usize::from(value.is_some())
                    + parts.iter().map(|p| p.children.len()).sum::<usize>(),
            );
            if let Some(value) = value {
                self.validate_at(graph, graph.get(*value)?, value.0)?;
                support_factors.push(graph.get(*value)?.support.clone());
            }
            for part in parts {
                self.tick()?;
                for &child in &part.children {
                    self.tick()?;
                    if child.0 >= reference.0 {
                        return Err(internal!("再検査する子評価が既出でない").into());
                    }
                    pending.push(child);
                    support_factors.push(graph.get(child)?.support.clone());
                    self.tick()?;
                }
                self.tick()?;
            }
            let path_children: Vec<_> = parts
                .iter()
                .flat_map(|p| p.children.iter().copied())
                .collect();
            let path_support = self
                .path_used_support(graph, *expression, &path_children)?
                .unwrap_or_default();
            let expected_support = Support::sum(path_support, support_factors);
            if !node.support.same_facts(&expected_support, &self.control)? {
                return Err(internal!("評価の支持が元値・子評価に合わない").into());
            }
            self.tick()?;
        }
        self.results.cache.borrow_mut().rechecked.extend(checked);
        Ok(())
    }
    // LawInstance の適用根拠を元 guard/body と同じ束縛で照合する。
    fn application(
        &self,
        graph: &Graph,
        instance: &Node,
    ) -> Result<(NodeRef, Option<NodeRef>), ValidationFailure> {
        let Some(Payload::LawInstance {
            name,
            body,
            guard,
            bindings,
            ..
        }) = &instance.payload
        else {
            return Err(internal!("LawInstance がない").into());
        };
        let declaration = self
            .indexes
            .inputs
            .law()
            .declarations()
            .get(name)
            .ok_or(internal!("適用の Law 宣言がない"))?;
        let archsig_input::law::model::Signature::Law {
            body: source_body,
            guard: source_guard,
            ..
        } = &declaration.signature
        else {
            return Err(internal!("適用対象が Law でない").into());
        };
        self.source_matches(graph, *body, *source_body)?;
        match (guard, source_guard) {
            (Some(expression), Some(id)) => self.source_matches(graph, *expression, *id)?,
            (None, None) => {}
            _ => return Err(internal!("適用 guard の元宣言不一致").into()),
        }
        let count = 1 + usize::from(guard.is_some());
        if instance.arguments.len() != count + bindings.len() {
            return Err(internal!("LawInstance の適用引数数が違う").into());
        }
        let body_evaluation = instance.arguments[0];
        let (expression, body_bindings, _) = self.evaluation(graph, body_evaluation)?;
        if expression != *body
            || body_bindings != bindings
            || self.expression_bindings(graph, expression)? != bindings
        {
            return Err(internal!("LawInstance の元 body 評価・束縛不一致").into());
        }
        self.recheck_evaluation(graph, body_evaluation)?;
        let guard_evaluation = if let Some(guard) = guard {
            let reference = instance.arguments[1];
            let (expression, guard_bindings, value) = self.evaluation(graph, reference)?;
            if expression != *guard
                || guard_bindings != bindings
                || self.expression_bindings(graph, expression)? != bindings
            {
                return Err(internal!("guard 評価の元出現・束縛不一致").into());
            }
            graph.boolean(value)?;
            self.recheck_evaluation(graph, reference)?;
            Some(reference)
        } else {
            None
        };
        for (binding, &argument) in bindings.iter().zip(&instance.arguments[count..]) {
            self.tick()?;
            if binding.value != argument {
                return Err(internal!("適用根拠の parameter identity 不一致").into());
            }
            self.tick()?;
        }
        let (support, scope) =
            self.application_context(graph, body_evaluation, guard_evaluation)?;
        if !instance.support.same_facts(&support, &self.control)? || instance.scope != scope {
            return Err(internal!("LawInstance の適用支持・範囲不一致").into());
        }
        Ok((body_evaluation, guard_evaluation))
    }
    fn application_context(
        &self,
        graph: &Graph,
        body: NodeRef,
        guard: Option<NodeRef>,
    ) -> Result<(Support, Scope), ValidationFailure> {
        let body_node = graph.get(body)?;
        let mut scope = body_node.scope.clone();
        let support = if let Some(guard) = guard {
            self.tick()?;
            let guard_node = graph.get(guard)?;
            scope.merge(&guard_node.scope);
            self.tick()?;
            Support::sum(
                Vec::new(),
                [body_node.support.clone(), guard_node.support.clone()],
            )
        } else {
            Support::sum(Vec::new(), [body_node.support.clone()])
        };
        Ok((support, scope))
    }
    fn application_at(
        &self,
        graph: &Graph,
        instance: NodeRef,
    ) -> Result<(NodeRef, Option<NodeRef>), ValidationFailure> {
        let node = graph.get(instance)?;
        for reference in &node.arguments {
            self.tick()?;
            if reference.0 >= instance.0 {
                return Err(internal!("LawInstanceの適用引数が既出でない").into());
            }
            self.tick()?;
        }
        self.application(graph, node)
    }
    fn validate_law_evaluation(
        &self,
        graph: &Graph,
        node: &Node,
        instance: NodeRef,
    ) -> Result<(), ValidationFailure> {
        let (body, guard) = self.application_at(graph, instance)?;
        let guard = guard.ok_or(internal!("省略 guard に適用集約評価を作っている"))?;
        if node.arguments != [instance, body, guard] {
            return Err(internal!("適用評価の元引数不一致").into());
        }
        let Some(Payload::Evaluation {
            expression,
            bindings,
            parts,
            value,
            applicability,
            ..
        }) = &node.payload
        else {
            return Err(internal!("適用評価でない").into());
        };
        let (body_expression, body_bindings, body_value) = self.evaluation(graph, body)?;
        let guard_value = graph.boolean(self.evaluation(graph, guard)?.2)?;
        let expected_applicability = match guard_value {
            Some(true) => "applicable",
            Some(false) => "not_applicable",
            None => "undetermined",
        };
        if bindings != body_bindings || *applicability != expected_applicability || parts.len() != 2
        {
            return Err(internal!("適用評価の元束縛・適用表示不一致").into());
        }
        if guard_value == Some(true) {
            if *expression != body_expression || *value != body_value {
                return Err(internal!("既知 true guard の元 body 評価不一致").into());
            }
        } else {
            let expected = self.conditional_value(graph, instance, *expression)?;
            if graph.boolean(*value)? != expected {
                return Err(internal!("条件付き Law 評価が全補完での含意値と違う").into());
            }
            if let Some(value) = value {
                let scalar = graph.get(*value)?;
                if !matches!(&scalar.rule, Rule::Construction("evaluation"))
                    || scalar.arguments != [instance, *expression]
                {
                    return Err(
                        internal!("条件付き Law 値が当該の元式・適用から導出されていない").into(),
                    );
                }
                self.validate_at(graph, scalar, value.0)?;
            }
        }
        for (part, evaluation) in parts.iter().zip([guard, body]) {
            self.tick()?;
            let (expression, _, value) = self.evaluation(graph, evaluation)?;
            let Some(Payload::Evaluation {
                parts: original, ..
            }) = &graph.get(evaluation)?.payload
            else {
                unreachable!()
            };
            if part.location
                != (Location::Law {
                    span: self.expression_span(graph, expression)?,
                })
                || part.value != value
                || part.residual
                    != original
                        .last()
                        .ok_or(internal!("元評価 part がない"))?
                        .residual
                || part.children != [evaluation]
            {
                return Err(internal!("適用評価 part の出現・値・子評価不一致").into());
            }
            self.tick()?;
        }
        let (support, scope) = self.application_context(graph, body, Some(guard))?;
        if !node.support.same_facts(&support, &self.control)? || node.scope != scope {
            return Err(internal!("適用評価の支持・範囲不一致").into());
        }
        Ok(())
    }
    fn instance_evaluation(
        &self,
        graph: &Graph,
        instance: NodeRef,
        evaluation: NodeRef,
    ) -> Result<NodeRef, ValidationFailure> {
        let (body, guard) = self.application_at(graph, instance)?;
        if guard.is_some() {
            self.validate_law_evaluation(graph, graph.get(evaluation)?, instance)?;
        } else if evaluation != body {
            return Err(internal!("省略 guard の元 body 評価不一致").into());
        }
        Ok(body)
    }
    fn evidence_operands(
        &self,
        graph: &Graph,
        node: &Node,
        instance: NodeRef,
    ) -> Result<(NodeRef, NodeRef, NodeRef), ValidationFailure> {
        if node.arguments.len() != 2 || node.arguments[0] != instance {
            return Err(internal!("証拠の構成入力不一致").into());
        }
        let evaluation = node.arguments[1];
        let body = self.instance_evaluation(graph, instance, evaluation)?;
        let (expression, _, value) = self.evaluation(graph, body)?;
        let span = self.expression_span(graph, expression)?;
        let expr = &self.indexes.inputs.law().exprs()[*self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(&span)
            .ok_or(internal!("証拠の元 AST がない"))?];
        let (law_expression, _, law_value) = self.evaluation(graph, evaluation)?;
        let conditional = matches!(
            &graph.get(law_expression)?.payload,
            Some(Payload::Transform { .. })
        );
        if !conditional && matches!(expr.kind, ExprKind::Binary { op, .. } if is_comparison(op)) {
            let Some(Payload::Evaluation { parts, .. }) = &graph.get(body)?.payload else {
                unreachable!()
            };
            if parts[0].children.len() != 2 {
                return Err(internal!("比較証拠の子評価数").into());
            }
            let (_, _, left) = self.evaluation(graph, parts[0].children[0])?;
            let (_, _, right) = self.evaluation(graph, parts[0].children[1])?;
            if left.is_none() || right.is_none() {
                let result = value.ok_or(internal!("未知左右の比較に確定Boolがない"))?;
                let scalar = graph.get(result)?;
                self.affine_comparison_source_analysis(graph, scalar, result.0)?;
                if scalar.arguments[..3] != [expression, parts[0].children[0], parts[0].children[1]]
                    || parts[0].residual != Some(scalar.arguments[4])
                    || graph.get(body)?.evidence != scalar.evidence
                {
                    return Err(internal!(
                        "未知左右の比較証拠が元実左右・残差・normalizationと違う"
                    )
                    .into());
                }
                return Ok((evaluation, parts[0].children[0], parts[0].children[1]));
            }
            Ok((
                evaluation,
                left.ok_or(internal!("左辺が未確定"))?,
                right.ok_or(internal!("右辺が未確定"))?,
            ))
        } else {
            let left = if conditional { law_value } else { value }
                .ok_or(internal!("Bool Law が未確定"))?;
            let supplied_right = match &node.payload {
                Some(Payload::Counterexample { right, .. }) => *right,
                Some(Payload::EvaluationEvidence { rhs, .. }) => *rhs,
                _ => return Err(internal!("証拠 payload の種類").into()),
            };
            if graph.scalar(supplied_right)? != &Scalar::Bool(true)
                || graph.get(supplied_right)?.arguments != [instance]
            {
                return Err(internal!("Bool 証拠の true 要求が違う").into());
            }
            let (body, guard) = self.application_at(graph, instance)?;
            let expected = self.application_context(graph, body, guard)?.1;
            if graph.get(supplied_right)?.scope != expected {
                return Err(internal!("固定true Scalarの範囲が元Law適用と違う").into());
            }
            Ok((evaluation, left, supplied_right))
        }
    }
    fn source_matches(&self, graph: &Graph, r: NodeRef, id: usize) -> Result<(), InternalError> {
        match &graph.get(r)?.payload {
            Some(Payload::Expression {
                location: Location::Law { span },
                ..
            }) if *span == self.indexes.inputs.law().exprs()[id].span => Ok(()),
            _ => Err(internal!("元式との出現不一致")),
        }
    }
    fn validate_type_binder_evaluation(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<bool, ValidationFailure> {
        let Some(Payload::Evaluation {
            expression,
            bindings,
            parts,
            value,
            applicability,
            ..
        }) = &node.payload
        else {
            return Ok(false);
        };
        let span = self.expression_span(graph, *expression)?;
        let Some(name) = self.find_name_token(span)? else {
            return Ok(false);
        };
        let Some((domain, expected)) = self.type_iteration_argument(graph, span, name, bindings)?
        else {
            return Ok(false);
        };
        let value = value.ok_or(internal!("型binder Evalの値がない"))?;
        if expression.0 >= limit
            || value.0 >= limit
            || domain.0 >= limit
            || graph.context_at(expression.0) != self.current_context(graph)
            || graph.context_at(value.0) != self.current_context(graph)
            || self.expression_bindings(graph, *expression)? != bindings
            || parts.len() != 1
            || parts[0].location != (Location::Law { span })
            || parts[0].value != Some(value)
            || !parts[0].children.is_empty()
            || parts[0].residual.is_some()
            || *applicability != "applicable"
            || node.ty != NodeType::Evaluation(expected.ty())
            || node.arguments != [*expression, value]
            || graph.scalar(value)? != &expected
            || graph.get(value)?.arguments != [domain]
            || !matches!(&graph.get(value)?.rule,Rule::Input {kind:"law",location:Location::Law {span:actual}} if *actual==span)
            || !node.evidence.is_empty()
            || !node.reasons.is_empty()
        {
            return Err(internal!("型binder Evaluationの元出現/値/Domain/Contextが違う").into());
        }
        self.validate_at(graph, graph.get(*expression)?, expression.0)?;
        self.validate_at(graph, graph.get(value)?, value.0)?;
        let analysis = self.analyze_source(graph, span, bindings)?;
        if node.scope != analysis.scope
            || !node.support.same_facts(&analysis.support, &self.control)?
            || analysis.known_value.as_ref() != Some(&expected)
        {
            return Err(internal!("型binder Evaluationの元Scope/支持が違う").into());
        }
        Ok(true)
    }
    fn can_borrow_domain(&self) -> bool {
        self.state
            .context
            .get()
            .is_none_or(|context| context.case.is_none())
            && self.state.universal_context.borrow().is_none()
            && self.state.completion_values.borrow().is_empty()
            && self.state.architecture.borrow().is_none()
            && self.indexes.object.is_none()
            && self.indexes.object_instance.is_none()
            && self.indexes.object_values.is_none()
            && self.indexes.primitive_valuation.is_none()
            && self.state.primitive_reads.borrow().is_none()
            && self.state.missing_slot_reads.borrow().is_none()
    }

    fn quant_input_source(
        &self,
        graph: &Graph,
        source: NodeRef,
        input: Option<NodeRef>,
        limit: usize,
    ) -> Result<(archsig_input::law::ast::ExprId, quantifier::Spec<'_>), ValidationFailure> {
        if source.0 >= limit
            || input.is_some_and(|input| input.0 >= limit)
            || graph.context_at(source.0) != self.current_context(graph)
            || input.is_some_and(|input| graph.context_at(input.0) != self.current_context(graph))
        {
            return Err(internal!("量化元Source/collectionの既出性・Contextが違う").into());
        }
        let id = *self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(&self.expression_span(graph, source)?)
            .ok_or(internal!("量化元ASTがない"))?;
        let spec = quantifier::spec(self.indexes.inputs.law(), id, &self.control)?;
        self.validate_at(graph, graph.get(source)?, source.0)?;
        Ok((id, spec))
    }
    fn quant_input(
        &self,
        graph: &Graph,
        source: NodeRef,
        input: Option<NodeRef>,
        limit: usize,
    ) -> Result<(quantifier::Spec<'_>, super::finite::Enumeration), ValidationFailure> {
        let (id, spec) = self.quant_input_source(graph, source, input, limit)?;
        let Some(input) = input else {
            if spec.domain.is_some() {
                return Err(internal!("In量化のcollection辺がない").into());
            }
            let values = self.owned_type_domain(
                graph,
                id,
                self.expression_bindings(graph, source)?,
                &mut |_, _| {},
            )?;
            return Ok((
                spec,
                super::finite::Enumeration {
                    values: values
                        .values
                        .ok_or(internal!("未知ownerから完全型Domainを生成した"))?,
                    scope: values.scope,
                    support: values.support,
                },
            ));
        };
        self.recheck_evaluation(graph, input)?;
        let (actual, bindings, value) = self.evaluation(graph, input)?;
        self.source_matches(
            graph,
            actual,
            spec.domain
                .ok_or(internal!("型量化にcollection元式を付けた"))?,
        )?;
        if self.expression_bindings(graph, source)? != bindings {
            return Err(internal!("量化collectionの宣言束縛が違う").into());
        }
        let items = match value.map(|r| graph.scalar(r)).transpose()? {
            Some(Scalar::List { element, items } | Scalar::Set { element, items })
                if *element == spec.element =>
            {
                items
            }
            _ => return Err(internal!("量化の既知collection/typeがない").into()),
        };
        let Scalar::Set { ref items, .. } = data::set(spec.element.clone(), items, &self.control)?
        else {
            unreachable!()
        };
        Ok((
            spec,
            super::finite::Enumeration {
                values: items.clone(),
                scope: graph.get(input)?.scope.clone(),
                support: graph.get(input)?.support.materialize(&self.control)?,
            },
        ))
    }
    fn domain_member(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
        domain: Option<DomainEnumeration<'_>>,
    ) -> Result<(), ValidationFailure> {
        if node.arguments.is_empty() || !matches!(&node.rule, Rule::Construction("domain")) {
            return Err(internal!("Domain要素の元辺が違う").into());
        }
        let source = node.arguments[0];
        let id = *self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(&self.expression_span(graph, source)?)
            .ok_or(internal!("Domain要素の元ASTがない"))?;
        let original = quantifier::spec(self.indexes.inputs.law(), id, &self.control)?;
        let mut expected = vec![source];
        if original.domain.is_some() {
            expected.push(
                *node
                    .arguments
                    .get(1)
                    .ok_or(internal!("In Domain要素にcollection辺がない"))?,
            );
        } else {
            expected.extend(self.owned_type_arguments(
                graph,
                id,
                self.expression_bindings(graph, source)?,
            )?);
        }
        if node.arguments != expected {
            return Err(internal!("Domain要素の元owner producer列が違う").into());
        }
        let borrowed = domain.filter(|domain| {
            original.domain.is_none()
                && domain.arguments == node.arguments
                && self.can_borrow_domain()
        });
        let owned;
        let (spec, enumeration) = if let Some(domain) = borrowed {
            let (_, spec) = self.quant_input_source(graph, source, None, limit)?;
            (spec, domain.enumeration)
        } else {
            let (spec, enumeration) = self.quant_input(
                graph,
                source,
                original.domain.and_then(|_| node.arguments.get(1).copied()),
                limit,
            )?;
            owned = enumeration;
            (spec, &owned)
        };
        let Some(value) = node.scalar_payload() else {
            return Err(internal!("Domain要素が通常値でない").into());
        };
        let input = graph.get(if spec.domain.is_some() {
            node.arguments[1]
        } else {
            source
        })?;
        let mut scope = input.scope.clone();
        scope.merge(&enumeration.scope);
        if value.ty() != spec.element
            || !data::contains(&enumeration.values, value, &self.control)?
            || !node
                .support
                .matches_flat(&enumeration.support, &self.control)?
            || node.scope != scope
            || !node.evidence.is_empty()
            || !node.reasons.is_empty()
        {
            return Err(internal!("Domain要素が元collection/型/支持/Scopeと違う").into());
        }
        Ok(())
    }
    fn validate_domain(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(), ValidationFailure> {
        let Some(Payload::Domain { ty, elements }) = &node.payload else {
            return Err(internal!("Domain payloadがない").into());
        };
        let source = *node
            .arguments
            .first()
            .ok_or(internal!("Domainの元Sourceがない"))?;
        let spec = quantifier::spec(
            self.indexes.inputs.law(),
            *self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(&self.expression_span(graph, source)?)
                .ok_or(internal!("Domain元ASTがない"))?,
            &self.control,
        )?;
        let offset = 1 + usize::from(spec.domain.is_some()) + spec.owners.len();
        let mut expected = vec![source];
        if spec.domain.is_some() {
            expected.push(
                *node
                    .arguments
                    .get(1)
                    .ok_or(internal!("In Domainにcollection辺がない"))?,
            );
        } else {
            expected.extend(
                self.owned_type_arguments(
                    graph,
                    *self
                        .indexes
                        .inputs
                        .law()
                        .program()
                        .expressions
                        .get(&self.expression_span(graph, source)?)
                        .ok_or(internal!("型Domain元ASTがない"))?,
                    self.expression_bindings(graph, source)?,
                )?,
            );
        }
        if node.ty != NodeType::Domain
            || !matches!(&node.rule, Rule::Construction("domain"))
            || node.arguments.len() != offset + elements.len()
            || node.arguments[offset..] != *elements
            || node.arguments.get(..offset) != Some(expected.as_slice())
        {
            return Err(internal!("Domainの型/規則/元辺が違う").into());
        }
        let (spec, enumeration) = self.quant_input(
            graph,
            source,
            if spec.domain.is_some() {
                node.arguments.get(1).copied()
            } else {
                None
            },
            limit,
        )?;
        if *ty != spec.element || elements.len() != enumeration.values.len() {
            return Err(internal!("Domainの元型/全要素数が違う").into());
        }
        let mut seen = Vec::new();
        for reference in elements {
            #[cfg(test)]
            if spec.domain.is_none() {
                data::observe_actual(
                    spec.span,
                    self.current_context(graph),
                    "ref_recheck",
                    seen.len(),
                );
            }
            self.tick()?;
            if reference.0 >= limit || graph.context_at(reference.0) != self.current_context(graph)
            {
                return Err(internal!("Domain要素の既出Contextが違う").into());
            }
            let member = graph.get(*reference)?;
            let domain =
                (spec.domain.is_none() && self.can_borrow_domain()).then_some(DomainEnumeration {
                    arguments: &node.arguments[..offset],
                    enumeration: &enumeration,
                });
            self.validate_at_with_domain(graph, member, reference.0, domain)?;
            if member.arguments != node.arguments[..offset] {
                return Err(internal!("Domain要素が別collection出現に属する").into());
            }
            let value = graph.scalar(*reference)?;
            if !data::contains(&enumeration.values, value, &self.control)?
                || data::contains(&seen, value, &self.control)?
            {
                return Err(internal!("Domain要素の漏れ/重複/別値").into());
            }
            seen.push(value.clone());
        }
        let input = graph.get(node.arguments[if spec.domain.is_some() { 1 } else { 0 }])?;
        let mut scope = input.scope.clone();
        scope.merge(&enumeration.scope);
        scope.add_quantifier(spec.descriptor(None, Some(self.current_context(graph))));
        self.order_quantifier_scope(graph, node.arguments[0], &mut scope)?;
        if node.scope != scope
            || !node
                .support
                .matches_flat(&enumeration.support, &self.control)?
            || !node.evidence.is_empty()
            || !node.reasons.is_empty()
        {
            return Err(internal!("DomainのScope/支持/証拠が違う").into());
        }
        Ok(())
    }
    /// 既知入力/ancestor、own、domain/bodyの順を実descriptorのまま保持する。
    pub(in crate::observed) fn order_quantifier_scope(
        &self,
        graph: &Graph,
        source: NodeRef,
        scope: &mut Scope,
    ) -> Result<(), ValidationFailure> {
        let original = graph.get(source)?;
        let mut order = original.scope.clone();
        if matches!(original.rule, Rule::OrdinarySource(_)) {
            let span = self.expression_span(graph, source)?;
            let context = graph.context_at(source.0);
            for descriptor in &scope.quantifiers {
                if descriptor.occurrence == span && descriptor.context == Some(context) {
                    order.add_quantifier(descriptor.clone());
                }
            }
        }
        scope.order_quantifiers_like(&order);
        Ok(())
    }
    fn quant_parts(
        &self,
        graph: &Graph,
        source: NodeRef,
        children: &[NodeRef],
        claimed: &Scope,
        limit: usize,
    ) -> Result<(SourceAnalysis, Option<NodeRef>), ValidationFailure> {
        let input = *children
            .first()
            .ok_or(internal!("量化collection辺がない"))?;
        if source.0 >= limit
            || input.0 >= limit
            || graph.context_at(source.0) != self.current_context(graph)
            || graph.context_at(input.0) != self.current_context(graph)
        {
            return Err(internal!("量化元の既出Contextが違う").into());
        }
        let span = self.expression_span(graph, source)?;
        let id = *self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(&span)
            .ok_or(internal!("量化ASTがない"))?;
        let spec = quantifier::spec(self.indexes.inputs.law(), id, &self.control)?;
        self.validate_at(graph, graph.get(source)?, source.0)?;
        let (bindings, known) = if let Some(domain) = spec.domain {
            self.recheck_evaluation(graph, input)?;
            let (expression, bindings, value) = self.evaluation(graph, input)?;
            self.source_matches(graph, expression, domain)?;
            (bindings, value.is_some())
        } else {
            self.validate_at(graph, graph.get(input)?, input.0)?;
            (self.expression_bindings(graph, source)?, true)
        };
        if self.expression_bindings(graph, source)? != bindings {
            return Err(internal!("量化元束縛が違う").into());
        }
        let mut own = claimed
            .quantifiers
            .iter()
            .filter(|q| q.occurrence == span && q.context == Some(self.current_context(graph)));
        let descriptor = own.next().ok_or(internal!("量化Scopeがない"))?;
        if own.next().is_some()
            || *descriptor != spec.descriptor(descriptor.domain, Some(self.current_context(graph)))
        {
            return Err(internal!("量化Scopeのkind/name/type/元出現が違う").into());
        }
        let mut scope = graph.get(input)?.scope.clone();
        scope.add_quantifier(descriptor.clone());
        self.order_quantifier_scope(graph, source, &mut scope)?;
        let mut support = vec![graph.get(input)?.support.clone()];
        let mut results = Vec::new();
        let mut seen = Vec::new();
        let mut seen_positions = BTreeSet::new();
        let finite = descriptor.domain;
        match known {
            false => {
                if finite.is_some() || children.len() != 1 {
                    return Err(internal!("未知collectionに域/instanceがある").into());
                }
            }
            true => {
                let domain = finite.ok_or(internal!("既知量化に有限Domainがない"))?;
                if domain.0 >= limit || graph.context_at(domain.0) != self.current_context(graph) {
                    return Err(internal!("量化Domainの既出Contextが違う").into());
                }
                self.validate_at(graph, graph.get(domain)?, domain.0)?;
                if if spec.domain.is_some() {
                    graph.get(domain)?.arguments.get(..2) != Some([source, input].as_slice())
                } else {
                    domain != input || graph.get(domain)?.arguments.first() != Some(&source)
                } {
                    return Err(internal!("量化Domainが別元collectionに属する").into());
                }
                let Some(Payload::Domain { elements, .. }) = &graph.get(domain)?.payload else {
                    return Err(internal!("量化域が有限でない").into());
                };
                if children.len() != 1 + elements.len() {
                    return Err(internal!("量化instance全coverageの件数が違う").into());
                }
                for body in &children[1..] {
                    self.tick()?;
                    if body.0 >= limit {
                        return Err(internal!("量化bodyが未来を指す").into());
                    }
                    let context = graph.context_at(body.0);
                    let index = context
                        .iteration
                        .ok_or(internal!("量化bodyにbinderContextがない"))?;
                    let record = graph
                        .iterations
                        .get(index)
                        .ok_or(internal!("量化binder元がない"))?;
                    if record.caller != self.current_context(graph)
                        || record.source != source
                        || record.domain != input
                        || record.finite != finite
                        || context.case != record.caller.case
                        || context.instance != record.caller.instance
                        || context.request != record.caller.request
                        || context.frame != record.caller.frame
                    {
                        return Err(internal!("量化bodyの元域/binder/親Contextが違う").into());
                    }
                    let inputs = self.iteration_input(graph, index)?;
                    let member = inputs.1.clone();
                    if matches!(graph.get(source)?.rule, Rule::OrdinarySource(_)) {
                        if !seen_positions.insert(record.position)
                            || elements.get(record.position) != record.producer.as_ref()
                        {
                            return Err(internal!("In量化の実member位置/全coverageが違う").into());
                        }
                    } else if !matches!(record.member, super::call::Member::SetElement(_))
                        || data::contains(&seen, &member, &self.control)?
                        || !elements
                            .iter()
                            .any(|r| graph.scalar(*r).is_ok_and(|v| v == &member))
                    {
                        return Err(internal!("量化binderの漏れ/重複/別要素").into());
                    }
                    seen.push(member);
                    self.recheck_evaluation(graph, *body)?;
                    let (expression, actual, value) = self.evaluation(graph, *body)?;
                    self.source_matches(graph, expression, spec.body)?;
                    if actual != bindings {
                        return Err(internal!("量化bodyの元宣言束縛が違う").into());
                    }
                    results.push(graph.boolean(value)?);
                    scope.merge(&graph.get(*body)?.scope);
                    support.push(graph.get(*body)?.support.clone());
                }
            }
        }
        // 各bodyの共通支持をN回展開せず、支持DAGのまま合成・照合する。
        #[cfg(test)]
        data::observe_actual(span, self.current_context(graph), "quant_parts_support", 0);
        let support = Support::sum(vec![], support);
        let failed = children.iter().any(|r| {
            graph.nodes[r.0]
                .reasons
                .iter()
                .any(|r| matches!(r.kind, ReasonKind::ConditionFailed { .. }))
        });
        let mut pending = false;
        for child in &children[usize::from(spec.domain.is_none())..] {
            pending |= self.evaluation_condition_pending(graph, *child)?;
        }
        let computed = if known && !failed && !pending {
            quantifier::reduce(spec.kind, &results, &self.control)?.map(Scalar::Bool)
        } else {
            None
        };
        if !matches!(graph.get(source)?.rule, Rule::OrdinarySource(_)) {
            let analysis = self.analyze_source(graph, span, bindings)?;
            if analysis.known_value != computed
                || !analysis.support.same_facts(&support, &self.control)?
                || !analysis.scope.source_compatible(&scope)
                || !graph.get(source)?.scope.source_compatible(&scope)
            {
                return Err(internal!("量化の元AST/Bool集約/支持/Scopeが違う").into());
            }
        }
        #[cfg(test)]
        data::observe_actual(
            span,
            self.current_context(graph),
            "quant_parts_support_verified",
            0,
        );
        Ok((
            SourceAnalysis {
                condition_failed: failed,
                condition_pending: pending,
                symbolic: None,
                comparison: None,
                affine: None,
                scalar_scope: computed.as_ref().map(|_| scope.clone()),
                scope,
                known_value: computed,
                support,
                missing: None,
            },
            finite,
        ))
    }
    fn quant_scalar(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<SourceAnalysis, ValidationFailure> {
        let Rule::Input {
            kind: "law",
            location: Location::Law { span },
        } = &node.rule
        else {
            return Err(internal!("量化Scalarの元規則がない").into());
        };
        let mut descriptors =
            node.scope.quantifiers.iter().filter(|q| {
                q.occurrence == *span && q.context == Some(self.current_context(graph))
            });
        let descriptor = descriptors
            .next()
            .ok_or(internal!("量化Scalarに自身の量化Scopeがない"))?;
        if descriptors.next().is_some() {
            return Err(internal!("量化Scalarに自身の域が複数ある").into());
        }
        let finite = descriptor
            .domain
            .ok_or(internal!("量化Scalarの実Domainがない"))?;
        let source = *graph
            .get(finite)?
            .arguments
            .first()
            .ok_or(internal!("量化ScalarのDomain元Sourceがない"))?;
        if self.expression_span(graph, source)? != *span {
            return Err(internal!("量化Scalarが別元出現のDomainを指す").into());
        }
        let spec = quantifier::spec(
            self.indexes.inputs.law(),
            *self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(span)
                .ok_or(internal!("量化Scalarの元ASTがない"))?,
            &self.control,
        )?;
        if !spec.owners.is_empty()
            && !self.field_source_producer_matches(
                graph,
                node,
                limit,
                source,
                self.expression_bindings(graph, source)?,
            )?
        {
            return Err(internal!("Owned型量化Scalarが元Sourceの実producerと違う").into());
        }
        let (analysis, domain) =
            self.quant_parts(graph, source, &node.arguments, &node.scope, limit)?;
        if !matches!(node.scalar_payload(),Some(value) if analysis.known_value.as_ref()==Some(value))
            || node.scope != analysis.scope
            || !node.support.same_facts(&analysis.support, &self.control)?
        {
            return Err(internal!("量化Scalarの値/元Scope/支持が違う").into());
        }
        self.quant_evidence(
            graph,
            source,
            domain,
            &node.arguments[1..],
            &analysis,
            &node.evidence,
        )?;
        Ok(analysis)
    }
    fn validate_quant_evaluation(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<bool, ValidationFailure> {
        let Some(Payload::Evaluation {
            expression,
            bindings,
            parts,
            value,
            applicability,
            ..
        }) = &node.payload
        else {
            return Ok(false);
        };
        let span = self.expression_span(graph, *expression)?;
        let Some(id) = self.indexes.inputs.law().program().expressions.get(&span) else {
            return Ok(false);
        };
        if !matches!(
            self.indexes.inputs.law().exprs()[*id].kind,
            ExprKind::Quant { .. }
        ) {
            return Ok(false);
        }
        if parts.len() != 1
            || parts[0].location != (Location::Law { span })
            || parts[0].value != *value
            || parts[0].residual.is_some()
            || *applicability != "applicable"
            || self.expression_bindings(graph, *expression)? != bindings
        {
            return Err(internal!("量化Evaluationの元part/束縛が違う").into());
        }
        let spec = quantifier::spec(self.indexes.inputs.law(), *id, &self.control)?;
        if spec.domain.is_none()
            && (!spec.owners.is_empty() || self.object_domain().is_some())
            && self.validate_owned_type_unknown(graph, node, *id, limit)?
        {
            return Ok(true);
        }
        let mut children = parts[0].children.clone();
        if spec.domain.is_none() {
            let domain = node
                .scope
                .quantifiers
                .iter()
                .find(|q| q.occurrence == span && q.context == Some(self.current_context(graph)))
                .and_then(|q| q.domain)
                .ok_or(internal!("型量化EvalのDomainがない"))?;
            children.insert(0, domain);
        }
        let (analysis, domain) =
            self.quant_parts(graph, *expression, &children, &node.scope, limit)?;
        if node.scope != analysis.scope
            || !node.support.same_facts(&analysis.support, &self.control)?
            || value.map(|r| graph.scalar(r)).transpose() != Ok(analysis.known_value.as_ref())
        {
            return Err(internal!("量化Evaluationの値/Scope/支持が違う").into());
        }
        let expected: Vec<_> = std::iter::once(*expression)
            .chain(parts[0].children.iter().copied())
            .chain(*value)
            .collect();
        if node.arguments != expected {
            return Err(internal!("量化Evaluationの元依存辺が違う").into());
        }
        if let Some(value) = value {
            if value.0 >= limit
                || graph.context_at(value.0) != self.current_context(graph)
                || graph.get(*value)?.arguments != children
            {
                return Err(internal!("量化結果のproducerが違う").into());
            }
            self.validate_at(graph, graph.get(*value)?, value.0)?;
            if graph.get(*value)?.evidence != node.evidence {
                return Err(internal!("量化Scalar/Evaluationの証拠が違う").into());
            }
        }
        self.quant_evidence(
            graph,
            *expression,
            domain,
            &children[1..],
            &analysis,
            &node.evidence,
        )?;
        let mut reasons = Vec::new();
        for child in &parts[0].children {
            reasons.extend(graph.get(*child)?.reasons.iter().cloned());
        }
        sort_reasons(&mut reasons);
        if node.reasons.len() != reasons.len()
            || node
                .reasons
                .iter()
                .zip(&reasons)
                .any(|(a, b)| a.wire() != b.wire())
        {
            return Err(internal!("量化が元missing/理由を捨てている").into());
        }
        Ok(true)
    }
    fn quant_evidence(
        &self,
        graph: &Graph,
        source: NodeRef,
        domain: Option<NodeRef>,
        bodies: &[NodeRef],
        analysis: &SourceAnalysis,
        evidence: &[NodeRef],
    ) -> Result<(), ValidationFailure> {
        let id = *self
            .indexes
            .inputs
            .law()
            .program()
            .expressions
            .get(&self.expression_span(graph, source)?)
            .ok_or(internal!("証拠量化ASTがない"))?;
        let spec = quantifier::spec(self.indexes.inputs.law(), id, &self.control)?;
        let exhaustive = matches!(
            (&analysis.known_value, spec.kind),
            (
                Some(Scalar::Bool(true)),
                archsig_input::law::ast::QuantKind::Forall
            ) | (
                Some(Scalar::Bool(false)),
                archsig_input::law::ast::QuantKind::Exists
            )
        );
        let mut full = false;
        let mut false_bodies = Vec::new();
        for reference in evidence {
            self.tick()?;
            self.validate_at(graph, graph.get(*reference)?, reference.0)?;
            match &graph.get(*reference)?.payload {
                Some(Payload::FiniteExhaustion {
                    domain: actual,
                    instances,
                    ..
                }) if Some(*actual) == domain
                    && instances.len() == bodies.len()
                    && instances.iter().all(|r| bodies.contains(r))
                    && graph.get(*reference)?.arguments.first() == Some(&source) =>
                {
                    if full {
                        return Err(internal!("全検査証拠が重複する").into());
                    }
                    full = true;
                }
                Some(Payload::Counterexample { .. })
                    if spec.kind == archsig_input::law::ast::QuantKind::Forall
                        && graph.get(*reference)?.arguments.get(..2)
                            == domain.map(|d| [source, d]).as_ref().map(|a| a.as_slice()) =>
                {
                    let body = *graph
                        .get(*reference)?
                        .arguments
                        .get(2)
                        .ok_or(internal!("量化反例のbodyがない"))?;
                    if !bodies.contains(&body) || false_bodies.contains(&body) {
                        return Err(internal!("量化反例が別body/重複である").into());
                    }
                    false_bodies.push(body);
                }
                _ => return Err(internal!("量化に別の証拠を添付している").into()),
            }
        }
        if full != exhaustive {
            return Err(internal!("全域判断に対応する全検査証拠がない/余分").into());
        }
        if spec.kind == archsig_input::law::ast::QuantKind::Forall {
            for body in bodies {
                self.tick()?;
                if graph.boolean(self.evaluation(graph, *body)?.2)? == Some(false)
                    && !false_bodies.contains(body)
                {
                    return Err(internal!("既知falseinstanceの反例を落としている").into());
                }
            }
        }
        Ok(())
    }
    pub(super) fn quant_bindings(
        &self,
        graph: &Graph,
        context: super::call::Context,
    ) -> Result<Vec<Binding>, ValidationFailure> {
        let mut records = Vec::new();
        let mut current = context.iteration;
        while let Some(index) = current {
            self.tick()?;
            let record = graph
                .iterations
                .get(index)
                .ok_or(internal!("反例binder元がない"))?;
            if record.caller.iteration.is_some_and(|p| p >= index) {
                return Err(internal!("反例binderの親が先行しない").into());
            }
            records.push(index);
            current = record.caller.iteration;
        }
        records.reverse();
        let first = *records.last().ok_or(internal!("量化反例に反復がない"))?;
        let mut bindings = self
            .expression_bindings(graph, graph.iterations[first].source)?
            .to_vec();
        for index in records {
            self.tick()?;
            let record = &graph.iterations[index];
            if let Some(domain) = record.finite {
                let spec = quantifier::spec(
                    self.indexes.inputs.law(),
                    *self
                        .indexes
                        .inputs
                        .law()
                        .program()
                        .expressions
                        .get(&self.expression_span(graph, record.source)?)
                        .ok_or(internal!("binder量化ASTがない"))?,
                    &self.control,
                )?;
                let Some(Payload::Domain { elements, .. }) = &graph.get(domain)?.payload else {
                    return Err(internal!("binderDomainがない").into());
                };
                let inputs = self.iteration_input(graph, index)?;
                let member = &inputs.1;
                let value = *elements
                    .iter()
                    .find(|r| graph.scalar(**r).is_ok_and(|v| v == member))
                    .ok_or(internal!("反例binder要素がDomainにない"))?;
                bindings.push(Binding {
                    name: spec.name.into(),
                    ty: spec.element,
                    value,
                });
            }
        }
        Ok(bindings)
    }
    fn quant_counter_parts(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(Vec<Binding>, NodeRef), ValidationFailure> {
        let [source, domain, body] = node.arguments.as_slice() else {
            return Err(internal!("量化反例の元依存辺数が違う").into());
        };
        if node.arguments.iter().any(|r| r.0 >= limit) {
            return Err(internal!("量化反例が未来を参照する").into());
        }
        self.validate_at(graph, graph.get(*domain)?, domain.0)?;
        self.recheck_evaluation(graph, *body)?;
        let context = graph.context_at(body.0);
        let record = graph
            .iterations
            .get(
                context
                    .iteration
                    .ok_or(internal!("量化反例のbinderContextがない"))?,
            )
            .ok_or(internal!("量化反例の反復がない"))?;
        if self.current_context(graph) != context
            || record.source != *source
            || record.finite != Some(*domain)
            || if record.domain == *domain {
                graph.get(*domain)?.arguments.first() != Some(source)
            } else {
                graph.get(*domain)?.arguments.get(..2) != Some([*source, record.domain].as_slice())
            }
        {
            return Err(internal!("量化反例が元Domain/body/binderに属さない").into());
        }
        let spec = quantifier::spec(
            self.indexes.inputs.law(),
            *self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(&self.expression_span(graph, *source)?)
                .ok_or(internal!("反例量化ASTがない"))?,
            &self.control,
        )?;
        if spec.kind != archsig_input::law::ast::QuantKind::Forall {
            return Err(internal!("forall以外のfalsebodyを全称反例にしている").into());
        }
        let (expression, _, value) = self.evaluation(graph, *body)?;
        self.source_matches(graph, expression, spec.body)?;
        let left = value.ok_or(internal!("未知bodyに反例がある"))?;
        if graph.scalar(left)? != &Scalar::Bool(false) {
            return Err(internal!("量化反例のbodyがfalseでない").into());
        }
        Ok((self.quant_bindings(graph, context)?, left))
    }
    fn validate_quant_counter(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(), ValidationFailure> {
        if node.ty != NodeType::Evidence
            || !matches!(&node.rule, Rule::Construction("evidence"))
            || !node.evidence.is_empty()
            || node.judgment.is_some()
        {
            return Err(internal!("量化反例の型/規則/証拠が違う").into());
        }
        let (expected, left) = self.quant_counter_parts(graph, node, limit)?;
        let Some(Payload::Counterexample {
            bindings,
            left: actual,
            right,
            facts,
        }) = &node.payload
        else {
            return Err(internal!("量化反例payloadがない").into());
        };
        let body = graph.get(node.arguments[2])?;
        let mut support = graph
            .get(node.arguments[1])?
            .support
            .materialize(&self.control)?;
        support.extend(body.support.materialize(&self.control)?);
        support.sort();
        support.dedup();
        if bindings != &expected
            || *actual != left
            || graph.scalar(*right)? != &Scalar::Bool(true)
            || graph.get(*right)?.arguments != node.arguments
            || facts != &support
            || !node.support.matches_flat(&support, &self.control)?
            || node.scope != body.scope
            || !node.reasons.is_empty()
        {
            return Err(internal!("量化反例の実binder/falsebody/要求/支持/Scopeが違う").into());
        }
        self.validate_at(graph, graph.get(*right)?, right.0)?;
        Ok(())
    }
    fn validate_finite_exhaustion(
        &self,
        graph: &Graph,
        node: &Node,
        limit: usize,
    ) -> Result<(), ValidationFailure> {
        if node.ty != NodeType::Evidence
            || !matches!(&node.rule, Rule::Construction("evidence"))
            || node.judgment.is_some()
        {
            return Err(internal!("全検査証拠の型/規則が違う").into());
        }
        let Some(Payload::FiniteExhaustion {
            domain,
            checked,
            instances,
        }) = &node.payload
        else {
            return Err(internal!("全検査payloadがない").into());
        };
        let source = *node
            .arguments
            .first()
            .ok_or(internal!("全検査元Sourceがない"))?;
        let spec = quantifier::spec(
            self.indexes.inputs.law(),
            *self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(&self.expression_span(graph, source)?)
                .ok_or(internal!("全検査元量化がない"))?,
            &self.control,
        )?;
        let input = if spec.domain.is_none() {
            *domain
        } else {
            *graph
                .get(*domain)?
                .arguments
                .get(1)
                .ok_or(internal!("全検査元域Evalがない"))?
        };
        let children: Vec<_> = std::iter::once(input)
            .chain(instances.iter().copied())
            .collect();
        let (analysis, actual) = self.quant_parts(graph, source, &children, &node.scope, limit)?;
        let spec = quantifier::spec(
            self.indexes.inputs.law(),
            *self
                .indexes
                .inputs
                .law()
                .program()
                .expressions
                .get(&self.expression_span(graph, source)?)
                .ok_or(internal!("全検査元量化がない"))?,
            &self.control,
        )?;
        if actual != Some(*domain)
            || *checked != instances.len()
            || node.arguments
                != std::iter::once(source)
                    .chain([*domain])
                    .chain(instances.iter().copied())
                    .collect::<Vec<_>>()
            || !node.support.same_facts(&analysis.support, &self.control)?
            || node.scope != analysis.scope
            || !node.evidence.is_empty()
            || !node.reasons.is_empty()
            || !matches!(
                (spec.kind, analysis.known_value),
                (
                    archsig_input::law::ast::QuantKind::Forall,
                    Some(Scalar::Bool(true))
                ) | (
                    archsig_input::law::ast::QuantKind::Exists,
                    Some(Scalar::Bool(false))
                )
            )
        {
            return Err(internal!("全検査証拠の元域/coverage/body/件数/判断が違う").into());
        }
        Ok(())
    }
}
pub(crate) fn scalar_from(
    value: &Value,
    ty: &Type,
    law: &archsig_input::law::CheckedLaw,
    control: &Control,
) -> Result<Option<Scalar>, ValidationFailure> {
    match value {
        Value::Bool(b) if ty == &Type::Bool => Ok(Some(Scalar::Bool(*b))),
        Value::Ref { snapshot, subject } => Ok(ty.ref_target().map(|entity| Scalar::Subject {
            snapshot: snapshot.clone(),
            subject: subject.clone(),
            entity: entity.into(),
        })),
        _ => data::from_input(value, &ty.erase(), law, control),
    }
}
pub(crate) fn is_comparison(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
    )
}
// 元の条件と両枝だけから全補完で固定する値を求める。未知をBoolへ補わない。
pub(crate) fn conditional_branch(
    condition: Option<&Scalar>,
    left: Option<&Scalar>,
    right: Option<&Scalar>,
    law: &archsig_input::law::CheckedLaw,
    control: &Control,
) -> Result<Option<Scalar>, ValidationFailure> {
    control
        .checkpoint(Checkpoint::FiniteIteration)
        .map_err(ValidationFailure::Stop)?;
    let value = match condition {
        Some(Scalar::Bool(true)) => left.cloned(),
        Some(Scalar::Bool(false)) => right.cloned(),
        None => {
            let equal = if let Some((left, right)) = left.zip(right) {
                if left.ty() != right.ty() {
                    return Err(internal!("if の既知両枝の型が違う").into());
                }
                if super::path_value::contains_path(&left.ty(), control)? {
                    same_scalar_identity(left, right, control)?
                } else {
                    super::value_equality::equal(left, right, law, control)? == Some(true)
                }
            } else {
                false
            };
            if equal { left.cloned() } else { None }
        }
        _ => return Err(internal!("if の条件が Bool でない").into()),
    };
    control
        .checkpoint(Checkpoint::FiniteIteration)
        .map_err(ValidationFailure::Stop)?;
    Ok(value)
}
pub(crate) fn is_boolean_binary(op: BinOp) -> bool {
    matches!(op, BinOp::And | BinOp::Or | BinOp::Implies)
}
pub(crate) fn supports_binary(
    op: BinOp,
    input: &Type,
    law: &archsig_input::law::CheckedLaw,
    control: &Control,
) -> Result<bool, ValidationFailure> {
    if super::term::contains(input, law, control)? {
        return Ok(matches!(op, BinOp::Eq | BinOp::Ne | BinOp::In)
            && super::value_equality::supported(input, law, control)?);
    }
    if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::In)
        && super::path_value::result_type(input, control)?
    {
        return Ok(true);
    }
    if input == &Type::Bool {
        return Ok(matches!(op, BinOp::Eq | BinOp::Ne) || is_boolean_binary(op));
    }
    Ok(numeric::is_numeric_type(input, control)?
        && (matches!(
            op,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Eq | BinOp::Ne
        ) || matches!(input, Type::Z | Type::Q) && is_comparison(op)))
}
pub(crate) fn unary(
    op: UnOp,
    value: &Scalar,
    control: &Control,
) -> Result<Scalar, ValidationFailure> {
    match (op, value) {
        (UnOp::Not, Scalar::Bool(value)) => Ok(Scalar::Bool(!value)),
        _ => numeric::unary(op, value, control),
    }
}
/// 未知は通常値で埋めない。Bool の定数規則以外では両辺の既知値を要求する。
pub(crate) fn partial_binary(
    op: BinOp,
    left: Option<&Scalar>,
    right: Option<&Scalar>,
    law: &archsig_input::law::CheckedLaw,
    span: (usize, usize),
    control: &Control,
) -> Result<Option<Scalar>, ValidationFailure> {
    if !is_boolean_binary(op) {
        if let Some((a, b)) = left.zip(right) {
            if super::term::contains(&a.ty(), law, control)? {
                let value = match op {
                    BinOp::Eq | BinOp::Ne => super::value_equality::equal(a, b, law, control)?
                        .map(|v| if op == BinOp::Eq { v } else { !v }),
                    BinOp::In => match b {
                        Scalar::List { items, .. } | Scalar::Set { items, .. } => {
                            super::value_equality::contains(items, a, law, control)?
                        }
                        _ => return Err(internal!("Term所属の右辺が有限containerでない").into()),
                    },
                    _ => return Err(internal!("Termを未対応の二項演算へ渡した").into()),
                };
                return Ok(value.map(Scalar::Bool));
            }
        }
        return left
            .zip(right)
            .map(|(left, right)| binary(op, left, right, law, span, control))
            .transpose();
    }
    let boolean = |value: &Scalar| match value {
        Scalar::Bool(value) => Ok(*value),
        _ => Err(ValidationFailure::from(internal!(
            "Bool 論理演算の値が Bool でない"
        ))),
    };
    let left = left.map(boolean).transpose()?;
    let right = right.map(boolean).transpose()?;
    let value = match op {
        BinOp::And => match (left, right) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        },
        BinOp::Or => match (left, right) {
            (Some(true), _) | (_, Some(true)) => Some(true),
            (Some(false), Some(false)) => Some(false),
            _ => None,
        },
        BinOp::Implies => conditional_bool(left, right),
        _ => unreachable!("Bool 論理演算だけを選択済み"),
    };
    Ok(value.map(Scalar::Bool))
}
pub(crate) fn binary(
    op: BinOp,
    left: &Scalar,
    right: &Scalar,
    law: &archsig_input::law::CheckedLaw,
    span: (usize, usize),
    control: &Control,
) -> Result<Scalar, ValidationFailure> {
    let unsupported = || ValidationFailure::UnsupportedExpression {
        location: Location::Law { span },
        feature: "Term外延比較に必要な算法".into(),
    };
    if op == BinOp::In {
        let (element, items) = match right {
            Scalar::List { element, items } | Scalar::Set { element, items } => (element, items),
            _ => return Err(internal!("inの右辺がList/Setでない").into()),
        };
        if &left.ty() != element {
            return Err(internal!("in要素型が違う").into());
        };
        return Ok(Scalar::Bool(
            super::value_equality::contains(items, left, law, control)?.ok_or_else(unsupported)?,
        ));
    }
    if matches!(op, BinOp::Eq | BinOp::Ne) {
        let equal =
            super::value_equality::equal(left, right, law, control)?.ok_or_else(unsupported)?;
        return Ok(Scalar::Bool(if op == BinOp::Eq { equal } else { !equal }));
    }
    if let (Scalar::Bool(a), Scalar::Bool(b)) = (left, right) {
        let value = match op {
            BinOp::Eq => a == b,
            BinOp::Ne => a != b,
            BinOp::And => *a && *b,
            BinOp::Or => *a || *b,
            BinOp::Implies => !*a || *b,
            _ => return Err(internal!("未実装の Bool 演算").into()),
        };
        return Ok(Scalar::Bool(value));
    }
    numeric::binary(op, left, right, control)
}

/// 元producerの保存値を、数学的な外延等値とは分けて照合する。
pub(super) fn same_scalar_identity(
    a: &Scalar,
    b: &Scalar,
    control: &Control,
) -> Result<bool, ValidationFailure> {
    validation_identity::scalar(a, b, control)
}

#[cfg(test)]
mod iteration_tests;
#[cfg(test)]
mod validation_snapshot_tests;

#[cfg(test)]
mod resolved_prefix_tests {
    use super::*;

    #[test]
    fn rejected_short_quantifier_domain_retains_typed_prefix_metadata() {
        let definitions = include_str!("../../../../tests/fixtures/counter.atoms.json")
            .replace("\"type\": \"Z\"", "\"type\": [\"List\", \"Z\"]");
        let checked =
            archsig_input::definition::check_definitions(&[("counter", definitions.as_bytes())])
                .unwrap();
        let digest = &checked.vocabularies()["Counter"].digest;
        let law = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading CountCheck {{
  use vocabulary Counter version "1" digest "{digest}";
  view all(s: State): Bool = forall x in s.count . x = x;
}}"#
        );
        let map = include_str!("../../../../tests/fixtures/counter.archmap.json")
            .replace(
                "sha256:388baddb5f87b80f4448ce9be21a4800c92a11001ab356936b14b6d5fb438a11",
                digest,
            )
            .replace("\"value\": \"2\"", "\"value\": [\"2\", \"3\"]");
        let inputs = archsig_input::input::check_inputs(
            archsig_input::input::InputSources::from_bytes(
                vec![definitions.into_bytes()],
                law.as_bytes().to_vec(),
                map.into_bytes(),
            ),
            &Control::unlimited(),
        )
        .unwrap();
        let start = law.find("s.count").unwrap();
        let environment = Environment::new(&inputs, &Control::unlimited()).unwrap();
        let candidates = &inputs.law().program().dotted_candidates[&(start, start + 1)];
        assert!(
            candidates.len() > 1,
            "short rejected and longer accepted candidates share the token prefix"
        );
        for (id, _) in candidates {
            assert!(inputs.law().program().nodes[*id].lexical.is_some());
        }
        let (id, count) = environment
            .dotted_prefix((start, start + 1))
            .unwrap()
            .unwrap();
        assert_eq!(count, 1);
        let types = environment.dotted_prefixes(id).unwrap();
        assert_eq!(types[0].1, Type::Ref("Counter.State".into()));
        assert_eq!(types[1].1, Type::List(Box::new(Type::Z)));
    }
}

#[cfg(test)]
#[path = "environment/source_cache_tests.rs"]
mod source_cache_tests;

mod validation_checkpoint;

#[cfg(test)]
#[path = "environment/name_token_tests.rs"]
mod name_token_tests;
