//! 明示束縛の参照・原始 field と Z/Bool 演算を原 AST から評価する。
use super::result::Support;
use archsig_common::internal::InternalError;
pub(super) mod delivery;
mod term_comparison_evaluate;
use super::{
    PreparedObserved, data,
    environment::{
        Environment, SourceAnalysis, conditional_branch, is_boolean_binary, is_comparison,
        partial_binary, supports_binary, unary,
    },
    numeric, prepare_observed,
    request::{QuestionKind, Request, Selector},
    result::*,
};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::{issue::Location, types::Type};
use archsig_input::{
    archmap::Slot,
    law::{
        ast::{BinOp, ExprId, ExprKind, Role, UnOp},
        model::{Declaration, Param, Signature},
    },
};
use archsig_input::{input::InputSources, result::Signal};
use std::collections::BTreeMap;
mod answer_projection_condition;
mod completion;
mod dependent_family;
mod family;
mod owned_call;
mod owned_family;
mod owned_type;
mod path;
mod universal;

pub fn evaluate_observed_bytes(
    sources: InputSources,
    texts: &[&str],
    control: &Control,
) -> Result<ObservedEvaluation, EvaluationFailure> {
    let prepared = prepare_observed(sources, texts, control).map_err(EvaluationFailure::Prepare)?;
    evaluate_observed(prepared, control)
}

#[derive(Debug)]
enum Failure {
    Stop(Signal),
    Internal(InternalError),
    NotImplemented { location: Location, feature: String },
}
impl From<ValidationFailure> for Failure {
    fn from(v: ValidationFailure) -> Self {
        match v {
            ValidationFailure::Internal(s) => Self::Internal(s),
            ValidationFailure::Stop(s) => Self::Stop(s),
            ValidationFailure::UnsupportedExpression { location, feature } => {
                Self::NotImplemented { location, feature }
            }
        }
    }
}
impl From<InternalError> for Failure {
    fn from(s: InternalError) -> Self {
        Self::Internal(s)
    }
}
impl From<Signal> for Failure {
    fn from(s: Signal) -> Self {
        Self::Stop(s)
    }
}
/// Scalar ownership is independent of trace storage. Native constructions keep
/// an explicit trace dependency until their own component ownership is separated.
#[derive(Clone, Debug)]
enum RuntimeValue {
    Unknown,
    Scalar {
        producer: NodeRef,
        scalar: std::sync::Arc<Scalar>,
    },
    Native {
        producer: NodeRef,
    },
}
impl RuntimeValue {
    fn from_recorded(graph: &Graph, value: Option<NodeRef>) -> Result<Self, InternalError> {
        Ok(match value {
            None => Self::Unknown,
            Some(producer) => match &graph.get(producer)?.payload {
                Some(Payload::Scalar(scalar)) => Self::Scalar {
                    producer,
                    scalar: scalar.clone(),
                },
                _ => Self::Native { producer },
            },
        })
    }
    fn producer(&self) -> Option<NodeRef> {
        match self {
            Self::Unknown => None,
            Self::Scalar { producer, .. } | Self::Native { producer } => Some(*producer),
        }
    }
    fn scalar<'v>(&'v self, graph: &'v Graph) -> Result<Option<&'v Scalar>, InternalError> {
        match self {
            Self::Unknown => Ok(None),
            Self::Scalar { scalar, .. } => Ok(Some(scalar.as_ref())),
            Self::Native { producer } => graph.scalar(*producer).map(Some),
        }
    }
}
#[derive(Clone, Debug)]
enum Quantified {
    Recorded(Evaluated),
    Closed(delivery::ClosedBody),
}
#[derive(Clone, Debug)]
struct Evaluated {
    expression: NodeRef,
    evaluation: NodeRef,
    runtime_value: RuntimeValue,
    scope: Scope,
    support: Support,
    reasons: Vec<Reason>,
    comparison: Option<(NodeRef, NodeRef)>,
    residual: Option<NodeRef>,
}
impl Evaluated {
    fn value(&self) -> Option<NodeRef> {
        self.runtime_value.producer()
    }
    fn scalar<'v>(&'v self, graph: &'v Graph) -> Result<Option<&'v Scalar>, InternalError> {
        self.runtime_value.scalar(graph)
    }
}
/// 公開relationの元instanceに対する、通常Evaluatorの完成済み部分。
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::observed) struct RelationSide {
    pub expression: NodeRef,
    pub evaluation: NodeRef,
    pub value: Option<NodeRef>,
    pub support: Vec<Fact>,
    pub scope: Scope,
    pub reasons: Vec<Reason>,
}
pub(in crate::observed) fn instance_expression<'a>(
    environment: &'a Environment<'a>,
    graph: &mut Graph,
    control: &Control,
    request: &'a Request,
    declaration: &'a Declaration,
    instance: usize,
    expression: usize,
) -> Result<RelationSide, ValidationFailure> {
    let previous = graph.active;
    let record = graph
        .instances
        .get(instance)
        .ok_or(internal!("relation評価の元instanceがない"))?;
    graph.active = super::call::Context {
        instance: Some(instance),
        ..record.caller
    };
    let result = (|| {
        let _architecture = environment.enter_architecture(graph)?;
        let (bindings, base) = environment.instance_evaluation_bindings(graph, instance)?;
        let mut evaluator = Evaluator {
            environment,
            graph,
            control,
            request,
            declaration,
            bindings,
            lexical: BTreeMap::new(),
            formal: BTreeMap::new(),
            base,
            retained_scope: Scope::default(),
            reasons: vec![],
            completed: BTreeMap::new(),
            answer_evaluation: None,
            verified_observed: None,
            completing: false,
            finite_universal: None,
            sources: BTreeMap::new(),
        };
        evaluator
            .environment
            .require_native_law_expression(evaluator.graph, expression)?;
        let plan =
            environment.universal_family_plan(evaluator.graph, request, &evaluator.bindings)?;
        let result = if let Some(plan) = plan {
            evaluator.universal_expression_evaluation(plan, expression)
        } else {
            evaluator.eval(expression)
        };
        match result {
            Ok(value) => Ok(RelationSide {
                expression: value.expression,
                evaluation: value.evaluation,
                value: value.value(),
                support: value.support.materialize(control)?,
                scope: value.scope,
                reasons: value.reasons,
            }),
            Err(Failure::Stop(s)) => Err(ValidationFailure::Stop(s)),
            Err(Failure::Internal(s)) => Err(ValidationFailure::Internal(s)),
            Err(Failure::NotImplemented { location, feature }) => {
                Err(ValidationFailure::UnsupportedExpression { location, feature })
            }
        }
    })();
    graph.active = previous;
    result
}

pub(in crate::observed) fn instance_law<'a>(
    environment: &'a Environment<'a>,
    graph: &mut Graph,
    control: &Control,
    request: &'a Request,
    declaration: &'a Declaration,
    instance: usize,
) -> Result<Answer, ValidationFailure> {
    let previous = graph.active;
    let record = graph
        .instances
        .get(instance)
        .ok_or(internal!("Law判断の元instanceがない"))?;
    graph.active = super::call::Context {
        instance: Some(instance),
        ..record.caller
    };
    let result = (|| {
        let Signature::Law {
            params,
            guard,
            body,
            role,
        } = &declaration.signature
        else {
            return Err(internal!("Law判断の元宣言がLawでない").into());
        };
        let _architecture = environment.enter_architecture(graph)?;
        let (bindings, base) = environment.instance_evaluation_bindings(graph, instance)?;
        let mut evaluator = Evaluator {
            environment,
            graph,
            control,
            request,
            declaration,
            bindings,
            lexical: BTreeMap::new(),
            formal: BTreeMap::new(),
            base,
            retained_scope: Scope::default(),
            reasons: vec![],
            completed: BTreeMap::new(),
            answer_evaluation: None,
            verified_observed: None,
            completing: false,
            finite_universal: None,
            sources: BTreeMap::new(),
        };
        let plan = if let Some(plan) =
            environment.universal_family_plan(evaluator.graph, request, &evaluator.bindings)?
        {
            Some(plan)
        } else if guard.is_none()
            && matches!(
                environment.indexes.inputs.law().exprs()[*body].kind,
                ExprKind::Quant { .. }
            )
        {
            environment.universal_quantifier_plan(evaluator.graph, *body, &evaluator.bindings)?
        } else {
            None
        };
        let answer = if let Some(plan) = plan {
            evaluator.universal_law_answer(plan, Some(*role))
        } else {
            evaluator.answer_regular(params, *guard, *body, Some(*role))
        };
        match answer {
            Ok(value) => Ok(value),
            Err(Failure::Stop(s)) => Err(ValidationFailure::Stop(s)),
            Err(Failure::Internal(s)) => Err(ValidationFailure::Internal(s)),
            Err(Failure::NotImplemented { location, feature }) => {
                Err(ValidationFailure::UnsupportedExpression { location, feature })
            }
        }
    })();
    graph.active = previous;
    result
}

pub(in crate::observed) fn relation_side<'a>(
    environment: &'a Environment<'a>,
    graph: &mut Graph,
    control: &Control,
    request: &'a Request,
    declaration: &'a Declaration,
    instance: usize,
    expression: usize,
) -> Result<RelationSide, ValidationFailure> {
    instance_expression(
        environment,
        graph,
        control,
        request,
        declaration,
        instance,
        expression,
    )
}

/// commit 済みの元式。未検査の分析結果とは区別し、通常値には使用しない。
#[derive(Clone, Debug)]
struct SourceHandle {
    condition_failed: bool,
    condition_pending: bool,
    expression: NodeRef,
    scope: Scope,
    known_value: Option<Scalar>,
    missing: Option<Reason>,
}
struct Evaluator<'a, 'b> {
    environment: &'a Environment<'a>,
    graph: &'b mut Graph,
    control: &'b Control,
    request: &'a Request,
    declaration: &'a Declaration,
    bindings: Vec<Binding>,
    lexical: BTreeMap<String, Evaluated>,
    formal: BTreeMap<String, Evaluated>,
    base: Scope,
    // この Request で挿入済みの node が保持する評価範囲。root の完成とは独立。
    retained_scope: Scope,
    reasons: Vec<Reason>,
    completed: BTreeMap<ExprId, Evaluated>,
    answer_evaluation: Option<NodeRef>,
    // 補完開始前に元Controlで独立検査を終えた回答だけを、停止時に保持する。
    verified_observed: Option<Answer>,
    completing: bool,
    finite_universal: Option<universal::FiniteUniversal>,
    sources: BTreeMap<(usize, usize), SourceHandle>,
}
impl Evaluator<'_, '_> {
    fn tick(&mut self, point: Checkpoint) -> Result<(), Failure> {
        self.control.checkpoint(point).map_err(Failure::Stop)
    }
    fn push(&mut self, node: Node) -> Result<NodeRef, Failure> {
        self.environment.validate(self.graph, &node)?;
        let previous_nodes = self.graph.nodes.len();
        let scope = node.scope.clone();
        let result = self.graph.push(node).map_err(Failure::from);
        if self.graph.nodes.len() > previous_nodes {
            // 挿入後の post checkpoint が停止しても、既存 node の範囲を記録する。
            // 既に検査・保持したデータの転記であり、新しい意味導出を行わない。
            self.retained_scope.merge(&scope);
            if matches!(&result, Err(Failure::Stop(_))) {
                // post停止では、実際に挿入済みのnodeから元理由も転記する。
                self.reasons
                    .extend(self.graph.nodes[previous_nodes].reasons.iter().cloned());
            }
        }
        result
    }
    fn unsupported(&self, span: (usize, usize), feature: impl Into<String>) -> Failure {
        Failure::NotImplemented {
            location: Location::Law { span },
            feature: feature.into(),
        }
    }
    fn value(
        &mut self,
        value: Scalar,
        rule: Rule,
        arguments: Vec<NodeRef>,
        support: impl Into<Support>,
        scope: Scope,
    ) -> Result<NodeRef, Failure> {
        let ty = value.ty();
        self.push(Node {
            ty: NodeType::Value(ty),
            payload: Some(Payload::scalar(value)),
            rule,
            arguments,
            support: support.into(),
            evidence: vec![],
            judgment: None,
            scope,
            reasons: vec![],
        })
    }
    /// 欠測を含む算術・Term適用・射影が定数になる場合、元出現と実子評価から値を作る。
    fn affine_constant(
        &mut self,
        span: (usize, usize),
        ty: &Type,
        children: &[&Evaluated],
    ) -> Result<Option<NodeRef>, Failure> {
        let source = self
            .sources
            .get(&span)
            .cloned()
            .ok_or_else(|| Failure::Internal(internal!("算術の元Sourceがない")))?;
        let Some(known) = source.known_value else {
            return Ok(None);
        };
        if known.ty() != *ty {
            return Err(Failure::Internal(internal!("元算術の確定値の型が違う")));
        }
        let mut scope = source.scope;
        let mut support = vec![];
        for child in children {
            self.tick(Checkpoint::FiniteIteration)?;
            scope.merge(&child.scope);
            support.push(child.support.clone());
            self.tick(Checkpoint::FiniteIteration)?;
        }
        let support = Support::sum(vec![], support);
        let arguments = std::iter::once(source.expression)
            .chain(children.iter().map(|child| child.evaluation))
            .collect();
        let value = self.value(
            known,
            Rule::Input {
                kind: "law",
                location: Location::Law { span },
            },
            arguments,
            support,
            scope,
        )?;
        self.tick(Checkpoint::FiniteIteration)?;
        Ok(Some(value))
    }
    /// 元左右は欠測のまま保持し、差の全係数が消えた比較だけを導出する。
    fn affine_equality(
        &mut self,
        span: (usize, usize),
        ty: &Type,
        left: &Evaluated,
        right: &Evaluated,
    ) -> Result<Option<(NodeRef, NodeRef)>, Failure> {
        if !numeric::is_numeric_type(ty, self.control)? {
            return Ok(None);
        }
        let source = self
            .sources
            .get(&span)
            .cloned()
            .ok_or_else(|| Failure::Internal(internal!("アフィン比較の元Sourceがない")))?;
        let Some(known @ Scalar::Bool(_)) = source.known_value else {
            return Ok(None);
        };
        let Some((expected, residual)) =
            self.environment
                .affine_comparison(self.graph, span, &self.bindings)?
        else {
            return Err(Failure::Internal(internal!(
                "元比較の定数残差が再構成できない"
            )));
        };
        if known != expected || residual.ty() != *ty {
            return Err(Failure::Internal(internal!(
                "元比較の定数残差・Bool型が違う"
            )));
        }
        let own = source.expression;
        let mut scope = source.scope;
        scope.merge(&left.scope);
        scope.merge(&right.scope);
        let support = Support::sum(vec![], [left.support.clone(), right.support.clone()]);
        let difference = self.push(Node {
            ty: NodeType::Expression(ty.clone()),
            payload: Some(Payload::Transform {
                operation: TransformOp::Difference,
                operands: vec![left.expression, right.expression],
                bindings: self.bindings.clone(),
            }),
            rule: Rule::Construction("expression"),
            arguments: vec![own, left.evaluation, right.evaluation],
            support: support.clone(),
            evidence: vec![],
            judgment: None,
            scope: scope.clone(),
            reasons: vec![],
        })?;
        self.tick(Checkpoint::FiniteIteration)?;
        let residual = self.value(
            residual,
            Rule::Construction("evaluation"),
            vec![difference, own, left.evaluation, right.evaluation],
            support.clone(),
            scope.clone(),
        )?;
        self.tick(Checkpoint::FiniteIteration)?;
        let normalization = self.push(Node {
            ty: NodeType::Evidence,
            payload: Some(Payload::Normalization {
                before: difference,
                after: residual,
                steps: vec![left.expression, right.expression, difference],
            }),
            rule: Rule::Construction("evidence"),
            arguments: vec![own, left.evaluation, right.evaluation, difference, residual],
            support: support.clone(),
            evidence: vec![],
            judgment: None,
            scope: scope.clone(),
            reasons: vec![],
        })?;
        self.tick(Checkpoint::FiniteIteration)?;
        let value = self.push(Node {
            ty: NodeType::Value(Type::Bool),
            payload: Some(Payload::scalar(known)),
            rule: Rule::Input {
                kind: "law",
                location: Location::Law { span },
            },
            arguments: vec![
                own,
                left.evaluation,
                right.evaluation,
                difference,
                residual,
                normalization,
            ],
            support,
            evidence: vec![normalization],
            judgment: None,
            scope,
            reasons: vec![],
        })?;
        self.tick(Checkpoint::FiniteIteration)?;
        Ok(Some((value, residual)))
    }
    fn bind(&mut self, params: &[Param]) -> Result<(), Failure> {
        self.bind_parameters(params, false)
    }
    fn bind_parameters(&mut self, params: &[Param], defer_owned: bool) -> Result<(), Failure> {
        for p in params {
            self.tick(Checkpoint::FiniteIteration)?;
            let name = format!("bind.{}", p.name);
            let mut found = None;
            for argument in &self.request.arguments {
                self.tick(Checkpoint::FiniteIteration)?;
                if argument.name == name {
                    found = Some(argument);
                }
                self.tick(Checkpoint::FiniteIteration)?;
            }
            let Some(argument) = found else {
                if let Some(node) = self.environment.object_view_binding(self.graph, p)? {
                    self.base.merge(&node.scope);
                    let value = if let Some(value) =
                        self.environment.completion_fixed_binding(self.graph, p)?
                    {
                        value
                    } else {
                        self.push(node)?
                    };
                    self.bindings.push(Binding {
                        name: p.name.clone(),
                        value,
                        ty: p.ty.erase(),
                    });
                    continue;
                }
                return Err(
                    self.unsupported(p.span, format!("未束縛 parameter `{}` の全称評価", p.name))
                );
            };
            match &argument.value {
                Selector::Subject { snapshot, subject } => {
                    let s = self.environment.indexes.subject(snapshot, subject)?;
                    let scalar = Scalar::Subject {
                        snapshot: snapshot.clone(),
                        subject: subject.clone(),
                        entity: s.ty.to_string(),
                    };
                    if scalar.ty() != p.ty.erase() {
                        return Err(Failure::Internal(internal!("解決済み束縛の型が合わない")));
                    }
                    // 動的 owner が残る入力を、確認済みの所属として消費しない。
                    for constraint in &self.request.constraints {
                        self.tick(Checkpoint::FiniteIteration)?;
                        if constraint.parameter == p.name
                            && constraint.dynamic
                            && !self.environment.fixed_owned_binding(self.request, p)?
                            && !(defer_owned && matches!(p.ty, Type::Owned(..)))
                        {
                            return Err(self.unsupported(p.span, "動的 owner 制約の評価"));
                        }
                        self.tick(Checkpoint::FiniteIteration)?;
                    }
                    let scope =
                        self.environment
                            .indexes
                            .scope(s, &self.declaration.reading, None)?;
                    self.base.merge(&scope);
                    let r = self.value(
                        scalar,
                        Rule::Input {
                            kind: "subject",
                            location: Location::ArchMap {
                                pointer: s.pointer.clone(),
                                span: None,
                            },
                        },
                        vec![],
                        vec![Fact::from(archsig_input::archmap::FactData {
                            snapshot: snapshot.clone(),
                            subject: subject.clone(),
                            field: None,
                            atom: None,
                        })],
                        scope,
                    )?;
                    if let Some(node) =
                        self.environment
                            .owned_binding_node(self.graph, self.request, p, r)?
                    {
                        let value = self.push(node)?;
                        self.base.merge(&self.graph.get(value)?.scope);
                    }
                    self.bindings.push(Binding {
                        name: p.name.clone(),
                        value: r,
                        ty: p.ty.erase(),
                    });
                }
                Selector::Answer { .. } => {
                    if p.ty != p.ty.erase()
                        && !self.environment.fixed_owned_binding(self.request, p)?
                        && !(defer_owned
                            && self.environment.deferred_owned_binding(self.request, p)?)
                        && self
                            .request
                            .constraints
                            .iter()
                            .any(|constraint| constraint.parameter == p.name && constraint.dynamic)
                    {
                        return Err(self.unsupported(p.span, "Answer束縛の動的owner制約"));
                    }
                    let plan =
                        self.environment
                            .answer_binding(self.graph, &argument.value, p.span)?;
                    let actual = match &plan {
                        super::environment::AnswerBinding::Reference(value) => {
                            self.graph.get(*value)?.ty.clone()
                        }
                        super::environment::AnswerBinding::Projection(node) => node.ty.clone(),
                        super::environment::AnswerBinding::Inapplicable(_) => {
                            return Err(self.unsupported(p.span, "自由族のAnswer射影条件"));
                        }
                    };
                    if actual != NodeType::Value(p.ty.erase()) {
                        return Err(self.unsupported(p.span, "Answer構造成分の動的型不適合"));
                    }
                    let value = match plan {
                        super::environment::AnswerBinding::Reference(value) => value,
                        super::environment::AnswerBinding::Projection(node) => {
                            if let Some(value) =
                                self.environment.completion_fixed_binding(self.graph, p)?
                            {
                                value
                            } else {
                                self.push(node)?
                            }
                        }
                        super::environment::AnswerBinding::Inapplicable(_) => {
                            return Err(self.unsupported(p.span, "自由族のAnswer射影条件"));
                        }
                    };
                    if let Some(node) =
                        self.environment
                            .owned_binding_node(self.graph, self.request, p, value)?
                    {
                        let check = self.push(node)?;
                        self.base.merge(&self.graph.get(check)?.scope);
                    }
                    self.base.merge(&self.graph.get(value)?.scope);
                    self.bindings.push(Binding {
                        name: p.name.clone(),
                        value,
                        ty: p.ty.erase(),
                    });
                }
                Selector::Declaration { .. }
                | Selector::Enum { .. }
                | Selector::Degree { .. }
                | Selector::Ordinal { .. } => {
                    return Err(Failure::Internal(internal!(
                        "parameter に宣言 selector が残っている"
                    )));
                }
            }
            self.tick(Checkpoint::FiniteIteration)?;
        }
        Ok(())
    }
    fn source(&mut self, span: (usize, usize), ty: Type) -> Result<SourceHandle, Failure> {
        if let Some(source) = self.sources.get(&span) {
            self.graph
                .expect(source.expression, &NodeType::Expression(ty))?;
            return Ok(source.clone());
        }
        // この照合中の SourceAnalysis/PendingMissing は、まだ canonical な理由でない。
        let analysis = self
            .environment
            .analyze_source(self.graph, span, &self.bindings)?;
        // 照合が完了した pending の実入力範囲は、Source commit 前の停止でも残す。
        // canonical Missing はまだ作らず、実在 Ref との atomic commit まで待つ。
        self.retained_scope.merge(&analysis.scope);
        let node = Node {
            ty: NodeType::Expression(ty),
            payload: Some(Payload::Expression {
                location: Location::Law { span },
                parameters: vec![],
                bindings: self.bindings.clone(),
            }),
            rule: Rule::Input {
                kind: "law",
                location: Location::Law { span },
            },
            arguments: self
                .environment
                .source_arguments(self.graph, span, &self.bindings)?,
            support: vec![].into(),
            evidence: vec![],
            judgment: None,
            scope: analysis.scope.clone(),
            reasons: vec![],
        };
        self.environment.validate(self.graph, &node)?;
        let SourceAnalysis {
            condition_failed,
            condition_pending,
            scope,
            known_value,
            missing,
            ..
        } = analysis;
        let registry = &mut self.reasons;
        let retained = &mut self.retained_scope;
        let cache = &mut self.sources;
        let request = self.request.id.clone();
        self.graph.push_with_metadata(node, |expression| {
            // Source の実在 Ref と元 slot の理由を post checkpoint より先に同時確定する。
            // callback は検査済み metadata の転記のみで、入力を読まず新たに導出しない。
            let missing = missing.map(|pending| Reason {
                kind: ReasonKind::Missing,
                request,
                dependencies: vec![expression],
                missing: vec![pending.fact],
                location: Some(Location::Law { span }),
            });
            if let Some(reason) = &missing {
                registry.push(reason.clone());
            }
            retained.merge(&scope);
            cache.insert(
                span,
                SourceHandle {
                    condition_failed,
                    condition_pending,
                    expression,
                    scope,
                    known_value,
                    missing,
                },
            );
        })?;
        self.sources
            .get(&span)
            .cloned()
            .ok_or_else(|| Failure::Internal(internal!("Source commit cache がない")))
    }
    /// 対応済みの式だけを子→親で構成する。各 field は直ちに個別 commit する。
    fn prepare_source(&mut self, id: ExprId) -> Result<SourceHandle, Failure> {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            let expr = &self.environment.indexes.inputs.law().program().nodes[id];
            let span = expr.span;
            let ty = self
                .environment
                .indexes
                .inputs
                .law()
                .expr_type(id)
                .ok_or_else(|| Failure::Internal(internal!("元式の型がない")))?
                .clone();
            if self.environment.ordinary_source_eligible(self.graph, id)?
                && self.environment.ordinary_collection_domain(id)?.is_some()
            {
                return self.prepare_static_source(span, ty);
            }
            if let ExprKind::Dotted(_) = &expr.kind
                && matches!(
                    expr.lexical.as_ref().map(|lexical| lexical.source),
                    Some(archsig_input::law::ir::BindingSource::Iteration)
                )
                && self.graph.active.iteration.is_some()
                && self
                    .environment
                    .ordinary_binder(
                        self.graph,
                        self.environment.dotted_prefixes(id)?[0].0,
                        self.graph.nodes.len(),
                    )?
                    .is_some()
            {
                for (prefix, prefix_ty) in self.environment.dotted_prefixes(id)? {
                    self.prepare_static_source(prefix, prefix_ty)?;
                }
                return self
                    .sources
                    .get(&span)
                    .cloned()
                    .ok_or_else(|| Failure::Internal(internal!("In Dotted静的Source無し")));
            }
            if let Some(source) = self.sources.get(&span) {
                self.graph
                    .expect(source.expression, &NodeType::Expression(ty))?;
                return Ok(source.clone());
            }
            self.tick(Checkpoint::FiniteIteration)?;
            match &expr.kind {
                ExprKind::Int(_) if matches!(ty, Type::Z | Type::Q | Type::Fp(_)) => {}
                ExprKind::Bool(_) => {}
                ExprKind::Dotted(_)
                    if data::expression(
                        self.environment.indexes.inputs.law(),
                        id,
                        self.control,
                    )?
                    .is_some() =>
                {
                    self.environment
                        .composite_children(id)?
                        .ok_or_else(|| self.unsupported(span, "未対応Data constructor"))?;
                }
                ExprKind::Dotted(parts) => {
                    if !self.environment.ordinary_context(self.graph)? {
                        let first = parts
                            .first()
                            .ok_or_else(|| Failure::Internal(internal!("空のドット式")))?;
                        let lexical = expr.lexical.as_ref().ok_or_else(|| {
                            self.unsupported(span, "束縛変数以外を先頭とするドット式")
                        })?;
                        let parameter = lexical.ty.clone();
                        let mut owner = self.source(first.span, parameter)?;
                        // 元の各 token prefix を、その prefix 自身の検査済み型と範囲で
                        // commit する。最終型を中間 Ref の型として流用しない。
                        for (_index, (prefix, prefix_ty)) in self
                            .environment
                            .dotted_prefixes(id)?
                            .into_iter()
                            .enumerate()
                            .skip(1)
                        {
                            self.tick(Checkpoint::FiniteIteration)?;
                            if !(owner.condition_failed || owner.condition_pending)
                                && !matches!(owner.known_value, Some(Scalar::Subject { .. }))
                            {
                                return Err(
                                    self.unsupported(prefix, "未確定の参照からの field 読取り")
                                );
                            }
                            if !matches!(prefix_ty, Type::Bool | Type::Ref(_) | Type::Owned(_, _))
                                && !data::supported(
                                    &prefix_ty,
                                    self.environment.indexes.inputs.law(),
                                    self.control,
                                )?
                            {
                                return Err(
                                    self.unsupported(prefix, "Z/Bool/Ref 以外の原始 slot 評価")
                                );
                            }
                            owner = self.source(prefix, prefix_ty)?;
                            #[cfg(test)]
                            data::observe_actual(span, self.graph.active, "field_prepare", _index);
                            self.tick(Checkpoint::FiniteIteration)?;
                        }
                    } else {
                        let first = parts
                            .first()
                            .ok_or_else(|| Failure::Internal(internal!("空のドット式")))?;
                        let lexical = expr.lexical.as_ref().ok_or_else(|| {
                            self.unsupported(span, "束縛変数以外を先頭とするドット式")
                        })?;
                        let parameter = lexical.ty.clone();
                        if matches!(
                            lexical.source,
                            archsig_input::law::ir::BindingSource::Parameter
                                | archsig_input::law::ir::BindingSource::Let
                        ) {
                            self.field_source(first.span, parameter)?;
                        } else {
                            // In/型/pattern binderの値producerは、それぞれの専用規則に委ねる。
                            self.source(first.span, parameter)?;
                        }
                        for (_index, (prefix, prefix_ty)) in self
                            .environment
                            .dotted_prefixes(id)?
                            .into_iter()
                            .enumerate()
                            .skip(1)
                        {
                            self.field_source(prefix, prefix_ty)?;
                            #[cfg(test)]
                            data::observe_actual(span, self.graph.active, "field_prepare", _index);
                            self.tick(Checkpoint::FiniteIteration)?;
                        }
                    }
                }
                ExprKind::Field { base, .. } => {
                    if !self.environment.ordinary_context(self.graph)? {
                        let owner = self.prepare_source(*base)?;
                        if !(owner.condition_failed || owner.condition_pending)
                            && !matches!(owner.known_value, Some(Scalar::Subject { .. }))
                        {
                            return Err(self.unsupported(span, "未確定の参照からの field 読取り"));
                        }
                        if !matches!(ty, Type::Bool | Type::Ref(_) | Type::Owned(_, _))
                            && !data::supported(
                                &ty,
                                self.environment.indexes.inputs.law(),
                                self.control,
                            )?
                        {
                            return Err(self.unsupported(span, "Z/Bool/Ref 以外の原始 slot 評価"));
                        }
                    } else {
                        // 通常の実子はeval自身が静的Sourceから一度構成する。
                        // 親fieldの元出現準備で同じ子を先に意味評価しない。
                        if self
                            .environment
                            .ordinary_children(self.graph, *base)?
                            .is_none()
                        {
                            self.prepare_source_child(*base)?;
                        }
                        let source = self.field_source(span, ty)?;
                        self.tick(Checkpoint::FiniteIteration)?;
                        return Ok(source);
                    }
                }
                ExprKind::Quant { .. } => {
                    if self
                        .environment
                        .universal_quantifier_plan(self.graph, id, &self.bindings)?
                        .is_none()
                    {
                        let spec = super::quantifier::spec(
                            self.environment.indexes.inputs.law(),
                            id,
                            self.control,
                        )?;
                        if let Some(domain) = spec.domain {
                            self.prepare_source_child(domain)?;
                        }
                    }
                }
                ExprKind::Comprehension { domain, .. } => {
                    self.prepare_source_child(*domain)?;
                }
                ExprKind::Family { owner, .. } => {
                    self.prepare_source_child(*owner)?;
                }
                ExprKind::Match { scrutinee, .. } => {
                    self.prepare_source_child(*scrutinee)?;
                }
                ExprKind::Group(child) => {
                    self.prepare_source_child(*child)?;
                }
                ExprKind::Let { value, body, .. } => {
                    self.prepare_source_child(*value)?;
                    self.prepare_source_child(*body)?;
                }
                ExprKind::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    self.prepare_source_child(*cond)?;
                    self.prepare_source_child(*then_branch)?;
                    self.prepare_source_child(*else_branch)?;
                }
                ExprKind::Unary { op, operand }
                    if (*op == UnOp::Neg && numeric::is_numeric_type(&ty, self.control)?)
                        || (*op == UnOp::Not && ty == Type::Bool) =>
                {
                    self.prepare_source_child(*operand)?;
                }
                ExprKind::Binary { op, lhs, rhs } => {
                    let input_ty = self
                        .environment
                        .indexes
                        .inputs
                        .law()
                        .expr_type(*lhs)
                        .ok_or_else(|| Failure::Internal(internal!("二項演算の型")))?;
                    if !supports_binary(
                        *op,
                        input_ty,
                        self.environment.indexes.inputs.law(),
                        self.control,
                    )? {
                        return Err(self.unsupported(span, "対応済み Z/Bool 二項演算以外"));
                    }
                    self.prepare_source_child(*lhs)?;
                    self.prepare_source_child(*rhs)?;
                }
                ExprKind::Call { args, .. } if self.environment.named_view(id)?.is_some() => {
                    for &argument in args {
                        self.tick(Checkpoint::FiniteIteration)?;
                        self.prepare_source_child(argument)?;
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
                    let children = self
                        .environment
                        .composite_children(id)?
                        .ok_or_else(|| self.unsupported(span, "数値組・射影・rat 以外の構成"))?;
                    for child in children {
                        self.tick(Checkpoint::FiniteIteration)?;
                        self.prepare_source_child(child)?;
                        self.tick(Checkpoint::FiniteIteration)?;
                    }
                }
                _ => return Err(self.unsupported(span, format!("式形 {:?}", expr.kind))),
            }
            let source = self.source(span, ty)?;
            self.tick(Checkpoint::FiniteIteration)?;
            Ok(source)
        })
    }
    // 一つの原式出現へ位置・型・値・子評価・支持・欠測・比較左右・残差を対応付ける。
    // 独立に照合する各要素を、この内部の DAG 構成点で明示して渡す。
    #[allow(clippy::too_many_arguments)]
    fn finish(
        &mut self,
        span: (usize, usize),
        ty: Type,
        value: Option<NodeRef>,
        children: Vec<Evaluated>,
        own_support: impl Into<Support>,
        missing: Option<Fact>,
        comparison: Option<(NodeRef, NodeRef)>,
        residual: Option<NodeRef>,
    ) -> Result<Evaluated, Failure> {
        self.finish_with_reasons(
            span,
            ty,
            value,
            children,
            own_support,
            missing,
            comparison,
            residual,
            vec![],
        )
    }
    #[allow(clippy::too_many_arguments)]
    fn finish_with_reasons(
        &mut self,
        span: (usize, usize),
        ty: Type,
        value: Option<NodeRef>,
        children: Vec<Evaluated>,
        own_support: impl Into<Support>,
        missing: Option<Fact>,
        comparison: Option<(NodeRef, NodeRef)>,
        residual: Option<NodeRef>,
        reasons: Vec<Reason>,
    ) -> Result<Evaluated, Failure> {
        self.finish_with_evidence(
            span,
            ty,
            value,
            children,
            own_support,
            missing,
            comparison,
            residual,
            reasons,
            vec![],
        )
    }
    // 値が未生成でも、量化の正常instanceから既に得た反例を残す。
    #[allow(clippy::too_many_arguments)]
    fn finish_with_evidence(
        &mut self,
        span: (usize, usize),
        ty: Type,
        value: Option<NodeRef>,
        children: Vec<Evaluated>,
        own_support: impl Into<Support>,
        missing: Option<Fact>,
        comparison: Option<(NodeRef, NodeRef)>,
        residual: Option<NodeRef>,
        mut reasons: Vec<Reason>,
        partial_evidence: Vec<NodeRef>,
    ) -> Result<Evaluated, Failure> {
        let source = self
            .sources
            .get(&span)
            .cloned()
            .ok_or_else(|| Failure::Internal(internal!("評価前の Source がない")))?;
        self.graph
            .expect(source.expression, &NodeType::Expression(ty.clone()))?;
        if source.missing.as_ref().and_then(|r| r.missing.first()) != missing.as_ref() {
            return Err(Failure::Internal(internal!(
                "元 slot と commit 済み欠測理由が違う"
            )));
        }
        let mut scope = source.scope;
        for child in &children {
            scope.merge(&child.scope);
        }
        if let Some(value) = value {
            scope.merge_quantifiers(&self.graph.get(value)?.scope);
        }
        let expression = source.expression;
        let mut factors = vec![own_support.into()];
        for child in &children {
            self.tick(Checkpoint::FiniteIteration)?;
            factors.push(child.support.clone());
        }
        let support = Support::sum(vec![], factors);
        reasons.extend(self.environment.evaluation_child_reasons(
            self.graph,
            expression,
            &children.iter().map(|c| c.evaluation).collect::<Vec<_>>(),
        )?);
        if let Some(reason) = source.missing {
            reasons.push(reason);
        }
        let child_refs: Vec<_> = children.iter().map(|c| c.evaluation).collect();
        if let Some(reason) =
            self.environment
                .term_algorithm_reason(self.graph, expression, &child_refs)?
        {
            reasons.push(reason);
        }
        sort_reasons(&mut reasons);
        let evidence = if let Some(value) = value {
            if !partial_evidence.is_empty() {
                return Err(Failure::Internal(internal!("確定値に部分証拠を重ねている")));
            }
            self.graph.get(value)?.evidence.clone()
        } else {
            partial_evidence
        };
        let evaluation = self.push(Node {
            ty: NodeType::Evaluation(ty),
            payload: Some(Payload::Evaluation {
                environment: self.environment.state.architecture_ref(),
                expression,
                bindings: self.bindings.clone(),
                parts: vec![Part {
                    location: Location::Law { span },
                    value,
                    residual,
                    children: children.iter().map(|c| c.evaluation).collect(),
                }],
                value,
                applicability: "applicable",
            }),
            rule: Rule::Construction("evaluation"),
            arguments: std::iter::once(expression)
                .chain(children.iter().map(|c| c.evaluation))
                .chain(value)
                .collect(),
            support: support.clone(),
            evidence,
            judgment: None,
            scope: scope.clone(),
            reasons: reasons.clone(),
        })?;
        Ok(Evaluated {
            expression,
            evaluation,
            runtime_value: RuntimeValue::from_recorded(self.graph, value)?,
            scope,
            support,
            reasons,
            comparison,
            residual,
        })
    }
    fn eval(&mut self, id: ExprId) -> Result<Evaluated, Failure> {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            self.tick(Checkpoint::Expression)?;
            if let Some(active) = self.finite_universal.clone() {
                let result = self.universal_pointwise(
                    &active.context.plan,
                    active.context.template,
                    &active.context.domains,
                    id,
                )?;
                if let Some(current) = &mut self.finite_universal {
                    current.has_local_domains |= result.has_local_domains;
                }
                self.completed.insert(id, result.evaluated.clone());
                self.tick(Checkpoint::Expression)?;
                return Ok(result.evaluated);
            }
            if matches!(
                self.environment.indexes.inputs.law().exprs()[id].kind,
                ExprKind::Quant { .. }
            ) && let Some(plan) =
                self.environment
                    .universal_quantifier_plan(self.graph, id, &self.bindings)?
            {
                let value = self.universal_evaluation(plan)?.evaluated;
                self.completed.insert(id, value.clone());
                self.tick(Checkpoint::Expression)?;
                return Ok(value);
            }
            if self
                .environment
                .ordinary_children(self.graph, id)?
                .is_some()
            {
                return self.eval_ordinary(id);
            }
            self.prepare_source(id)?;
            #[cfg(test)]
            data::observe_actual(
                self.environment.indexes.inputs.law().exprs()[id].span,
                self.graph.active,
                "expression",
                0,
            );
            let value = self.eval_inner(id)?;
            // post checkpoint が停止しても検査済みの値と Evaluation を保持する。
            self.completed.insert(id, value.clone());
            #[cfg(test)]
            if matches!(
                self.environment.indexes.inputs.law().exprs()[id].kind,
                ExprKind::Call { .. }
            ) {
                data::observe_actual(
                    self.environment.indexes.inputs.law().exprs()[id].span,
                    self.graph.active,
                    "call_evaluation_complete",
                    0,
                );
            }
            self.tick(Checkpoint::Expression)?;
            Ok(value)
        })
    }
    fn eval_inner(&mut self, id: ExprId) -> Result<Evaluated, Failure> {
        let expr = &self.environment.indexes.inputs.law().program().nodes[id];
        let span = expr.span;
        let ty = self
            .environment
            .indexes
            .inputs
            .law()
            .expr_type(id)
            .ok_or_else(|| Failure::Internal(internal!("原式の型がない")))?
            .clone();
        match &expr.kind {
            ExprKind::Int(n) if matches!(ty, Type::Z | Type::Q | Type::Fp(_)) => {
                let v = self.value(
                    numeric::literal(n, &ty, self.control)?,
                    Rule::Input {
                        kind: "law",
                        location: Location::Law { span },
                    },
                    vec![],
                    vec![],
                    self.base.clone(),
                )?;
                self.finish(span, ty, Some(v), vec![], vec![], None, None, None)
            }
            ExprKind::Bool(b) => {
                let v = self.value(
                    Scalar::Bool(*b),
                    Rule::Input {
                        kind: "law",
                        location: Location::Law { span },
                    },
                    vec![],
                    vec![],
                    self.base.clone(),
                )?;
                self.finish(span, ty, Some(v), vec![], vec![], None, None, None)
            }
            ExprKind::Dotted(_)
                if data::expression(self.environment.indexes.inputs.law(), id, self.control)?
                    .is_some() =>
            {
                self.composite(id, span, ty)
            }
            ExprKind::Dotted(parts) => {
                let Some(first) = parts.first() else {
                    return Err(Failure::Internal(internal!("空のドット式")));
                };
                let lexical = expr
                    .lexical
                    .as_ref()
                    .ok_or_else(|| self.unsupported(span, "束縛変数以外を先頭とするドット式"))?;
                let parameter = matches!(
                    lexical.source,
                    archsig_input::law::ir::BindingSource::Parameter
                );
                if let Some((input, _, _)) = self.environment.ordinary_binder(
                    self.graph,
                    first.span,
                    self.graph.nodes.len(),
                )? {
                    let child = self.evaluated_reference(input)?;
                    // prepare_source has just committed every prefix in this
                    // activation. The intervening binder/reference lookups are
                    // readonly, so its cutoff and read metadata are unchanged.
                    // A read carrier or a subsequently enriched handle is not
                    // that static origin and keeps the fresh construction path.
                    let prepared = self
                        .sources
                        .get(&first.span)
                        .filter(|handle| {
                            !handle.condition_failed
                                && !handle.condition_pending
                                && handle.known_value.is_none()
                                && handle.missing.is_none()
                        })
                        .cloned();
                    let source = if let Some(handle) = prepared
                        && let Ok(node) = self.graph.get(handle.expression)
                        && node.ty == NodeType::Expression(lexical.ty.clone())
                        && matches!(&node.rule, Rule::OrdinarySource(Location::Law {span}) if *span == first.span)
                        && self.graph.context_at(handle.expression.0)
                            == self.environment.current_context(self.graph)
                        && handle.scope == node.scope
                        && matches!(&node.payload, Some(Payload::Expression {location:Location::Law {span}, bindings, parameters})
                            if *span == first.span && bindings == &self.bindings && parameters.is_empty())
                    {
                        handle
                    } else {
                        self.prepare_static_source(first.span, lexical.ty.clone())?
                    };
                    let mut current =
                        self.commit_ordinary(None, first.span, source.expression, vec![child])?;
                    for part in &lexical.projections {
                        current = self.field(
                            current,
                            &part.name,
                            (first.span.0, part.span.1),
                            parts.len() > 2,
                        )?;
                    }
                    return Ok(current);
                }
                let mut found = None;
                for binding in &self.bindings {
                    self.control.checkpoint(Checkpoint::FiniteIteration)?;
                    if parameter && binding.name == lexical.name {
                        found = Some(binding.clone());
                    }
                    self.control.checkpoint(Checkpoint::FiniteIteration)?;
                }
                // 宣言parameter と lexical alias を区別する。欠測の alias は
                // RHS Evaluation を指し、通常の Binding.value を捏造しない。
                let type_iteration = if matches!(
                    lexical.source,
                    archsig_input::law::ir::BindingSource::TypeQuantifier
                ) {
                    self.environment.type_iteration_argument(
                        self.graph,
                        first.span,
                        &lexical.name,
                        &self.bindings,
                    )?
                } else {
                    None
                };
                let iteration = if matches!(
                    lexical.source,
                    archsig_input::law::ir::BindingSource::Iteration
                ) {
                    self.environment.iteration_argument(
                        self.graph,
                        first.span,
                        &lexical.name,
                        &self.bindings,
                    )?
                } else {
                    None
                };
                let pattern = if matches!(
                    lexical.source,
                    archsig_input::law::ir::BindingSource::Pattern
                ) {
                    self.environment.pattern_argument(
                        self.graph,
                        first.span,
                        &lexical.name,
                        &self.bindings,
                    )?
                } else {
                    None
                };
                let mut current = if let Some((domain, known)) = type_iteration {
                    let scope = self
                        .sources
                        .get(&first.span)
                        .ok_or_else(|| Failure::Internal(internal!("型binderの元Sourceがない")))?
                        .scope
                        .clone();
                    let ty = known.ty();
                    let support = self.graph.get(domain)?.support.clone();
                    let value = self.value(
                        known,
                        Rule::Input {
                            kind: "law",
                            location: Location::Law { span: first.span },
                        },
                        vec![domain],
                        support.clone(),
                        scope,
                    )?;
                    self.finish(
                        first.span,
                        ty,
                        Some(value),
                        vec![],
                        support,
                        None,
                        None,
                        None,
                    )?
                } else if let Some((input, known)) = iteration {
                    let child = self.evaluated_reference(input)?;
                    self.lexical_result(first.span, known.ty(), Some(known), vec![child])?
                } else if let Some((input, known)) = pattern {
                    let child = self.evaluated_reference(input)?;
                    self.lexical_result(first.span, known.ty(), Some(known), vec![child])?
                } else if parameter && let Some(argument) = self.formal.get(&lexical.name).cloned()
                {
                    self.alias_result(first.span, argument.value(), vec![argument])?
                } else if let Some(binding) = found {
                    self.alias_result(first.span, Some(binding.value), vec![])?
                } else if matches!(lexical.source, archsig_input::law::ir::BindingSource::Let)
                    && let Some(rhs) = self.lexical.get(&lexical.name).cloned()
                {
                    self.alias_result(first.span, rhs.value(), vec![rhs])?
                } else {
                    return Err(self.unsupported(span, "束縛変数以外を先頭とするドット式"));
                };
                for part in &lexical.projections {
                    self.tick(Checkpoint::FiniteIteration)?;
                    current = self.field(
                        current,
                        &part.name,
                        (first.span.0, part.span.1),
                        parts.len() > 2,
                    )?;
                    self.tick(Checkpoint::FiniteIteration)?;
                }
                if parts.len() == 1 {
                    Ok(current)
                } else {
                    if self.graph.get(current.expression)?.ty != NodeType::Expression(ty) {
                        return Err(Failure::Internal(internal!("ドット式の解決型が違う")));
                    }
                    Ok(current)
                }
            }
            ExprKind::Field { base, .. } => {
                let base = self.eval(*base)?;
                self.field(
                    base,
                    expr.field
                        .as_ref()
                        .ok_or_else(|| Failure::Internal(internal!("元fieldの静的解決がない")))?,
                    span,
                    false,
                )
            }
            ExprKind::Family { owner, .. } => self.owned_family(id, *owner, span, ty),
            ExprKind::Quant { .. } => self.quantification(id),
            ExprKind::Comprehension {
                elem,
                domain,
                filter,
                ..
            } => self.comprehension(*domain, *elem, *filter, span, ty),
            ExprKind::Match { scrutinee, arms } => {
                let input = self.eval(*scrutinee)?;
                let selected = self.environment.select_match_arm(
                    self.graph,
                    id,
                    &self.bindings,
                    input.value().map(|v| self.graph.scalar(v)).transpose()?,
                    input.expression,
                )?;
                let mut children = vec![input];
                let known = if let Some(arm) = selected {
                    let body = self.eval(arms[arm].body)?;
                    let known = body
                        .value()
                        .map(|v| self.graph.scalar(v).cloned())
                        .transpose()?;
                    children.push(body);
                    known
                } else {
                    None
                };
                self.lexical_result(span, ty, known, children)
            }
            ExprKind::Let { name, value, body } => {
                let rhs = self.eval(*value)?;
                if self
                    .lexical
                    .insert(name.name.clone(), rhs.clone())
                    .is_some()
                {
                    return Err(Failure::Internal(internal!("let の名前が重複する")));
                }
                let result = self.eval(*body);
                self.lexical.remove(&name.name);
                let body = result?;
                let known = body
                    .value()
                    .map(|r| self.graph.scalar(r).cloned())
                    .transpose()?;
                self.lexical_result(span, ty, known, vec![rhs, body])
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let condition = self.eval(*cond)?;
                let left = self.eval(*then_branch)?;
                let right = self.eval(*else_branch)?;
                let known = conditional_branch(
                    condition
                        .value()
                        .map(|r| self.graph.scalar(r))
                        .transpose()?,
                    left.value().map(|r| self.graph.scalar(r)).transpose()?,
                    right.value().map(|r| self.graph.scalar(r)).transpose()?,
                    self.environment.indexes.inputs.law(),
                    self.control,
                )?;
                self.lexical_result(span, ty, known, vec![condition, left, right])
            }
            ExprKind::Group(child) => {
                let child = self.eval(*child)?;
                self.finish(
                    span,
                    ty,
                    child.value(),
                    vec![child],
                    vec![],
                    None,
                    None,
                    None,
                )
            }
            ExprKind::Unary { op, operand }
                if (*op == UnOp::Neg && numeric::is_numeric_type(&ty, self.control)?)
                    || (*op == UnOp::Not && ty == Type::Bool) =>
            {
                let operand = self.eval(*operand)?;
                if operand
                    .reasons
                    .iter()
                    .any(|r| matches!(r.kind, ReasonKind::ConditionFailed { .. }))
                {
                    return self.lexical_result(span, ty, None, vec![operand]);
                }
                let value = match operand.value() {
                    Some(r) => Some(self.value(
                        unary(*op, self.graph.scalar(r)?, self.control)?,
                        Rule::Input {
                            kind: "law",
                            location: Location::Law { span },
                        },
                        if *op == UnOp::Not {
                            vec![operand.evaluation]
                        } else {
                            vec![r]
                        },
                        operand.support.clone(),
                        operand.scope.clone(),
                    )?),
                    None if *op == UnOp::Neg => self.affine_constant(span, &ty, &[&operand])?,
                    None => None,
                };
                self.finish(span, ty, value, vec![operand], vec![], None, None, None)
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let input_ty = self
                    .environment
                    .indexes
                    .inputs
                    .law()
                    .expr_type(*lhs)
                    .ok_or_else(|| Failure::Internal(internal!("二項演算の型")))?;
                if !supports_binary(
                    *op,
                    input_ty,
                    self.environment.indexes.inputs.law(),
                    self.control,
                )? {
                    return Err(self.unsupported(span, "対応済み Z/Bool 二項演算以外"));
                }
                let left = self.eval(*lhs)?;
                let right = self.eval(*rhs)?;
                self.binary_from_evaluated(*op, input_ty, span, ty, left, right)
            }
            ExprKind::Call { args, .. } if self.environment.named_view(id)?.is_some() => {
                self.call(id, args, span, ty)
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
            | ExprKind::Call { .. } => self.composite(id, span, ty),
            _ => Err(self.unsupported(span, format!("式形 {:?}", expr.kind))),
        }
    }
    fn binary_from_evaluated(
        &mut self,
        op: BinOp,
        input_ty: &Type,
        span: (usize, usize),
        ty: Type,
        left: Evaluated,
        right: Evaluated,
    ) -> Result<Evaluated, Failure> {
        let source = self.source(span, ty.clone())?;
        if source.condition_pending
            || self
                .environment
                .evaluation_child_reasons(
                    self.graph,
                    source.expression,
                    &[left.evaluation, right.evaluation],
                )?
                .iter()
                .any(|r| matches!(r.kind, ReasonKind::ConditionFailed { .. }))
        {
            return self.lexical_result(span, ty, None, vec![left, right]);
        }
        let mut scope = left.scope.clone();
        scope.merge(&right.scope);
        let support = Support::sum(vec![], [left.support.clone(), right.support.clone()]);
        let pair = left.value().zip(right.value());
        let mut comparison = pair.filter(|_| is_comparison(op));
        #[cfg(test)]
        let previous = data::evaluation_context(Some((span, self.graph.active)));
        let computed = partial_binary(
            op,
            left.value().map(|r| self.graph.scalar(r)).transpose()?,
            right.value().map(|r| self.graph.scalar(r)).transpose()?,
            self.environment.indexes.inputs.law(),
            span,
            self.control,
        );
        #[cfg(test)]
        data::evaluation_context(previous);
        let known_value = computed?;
        let affine = if known_value.is_none() && matches!(op, BinOp::Eq | BinOp::Ne) {
            self.affine_equality(span, input_ty, &left, &right)?
        } else {
            None
        };
        if affine.is_some() {
            comparison = Some((left.evaluation, right.evaluation));
        }
        let value = if let Some(value) = known_value {
            let arguments = if is_boolean_binary(op) {
                vec![left.evaluation, right.evaluation]
            } else {
                let (l, r) =
                    pair.ok_or_else(|| Failure::Internal(internal!("既知二項演算の左右値がない")))?;
                vec![l, r]
            };
            let evidence =
                self.term_comparison_evidence(span, op, &left, &right, &support, &scope)?;
            Some(self.push(Node {
                ty: NodeType::Value(value.ty()),
                payload: Some(Payload::scalar(value)),
                rule: Rule::Input {
                    kind: "law",
                    location: Location::Law { span },
                },
                arguments,
                support: support.clone(),
                scope: scope.clone(),
                evidence,
                judgment: None,
                reasons: vec![],
            })?)
        } else if let Some((value, _)) = affine {
            Some(value)
        } else if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
            self.affine_constant(span, &ty, &[&left, &right])?
        } else {
            None
        };
        let residual = if let Some((_, residual)) = affine {
            Some(residual)
        } else if op == BinOp::Eq && numeric::is_numeric_type(input_ty, self.control)? {
            if let Some((l, r)) = comparison {
                Some(self.value(
                    numeric::binary(
                        BinOp::Sub,
                        self.graph.scalar(l)?,
                        self.graph.scalar(r)?,
                        self.control,
                    )?,
                    Rule::Construction("evaluation"),
                    vec![l, r],
                    support.clone(),
                    scope,
                )?)
            } else {
                None
            }
        } else {
            None
        };
        self.finish(
            span,
            ty,
            value,
            vec![left, right],
            vec![],
            None,
            comparison,
            residual,
        )
    }
    fn evaluated_reference(&self, reference: NodeRef) -> Result<Evaluated, Failure> {
        let node = self.graph.get(reference)?;
        let Some(Payload::Evaluation {
            expression, value, ..
        }) = &node.payload
        else {
            return Err(Failure::Internal(internal!("反復元がEvaluationでない")));
        };
        Ok(Evaluated {
            expression: *expression,
            evaluation: reference,
            runtime_value: RuntimeValue::from_recorded(self.graph, *value)?,
            scope: node.scope.clone(),
            support: node.support.clone(),
            reasons: node.reasons.clone(),
            comparison: None,
            residual: None,
        })
    }
    // 反復ごとの評価 cache と lexical/base を隔離し、失敗・停止でも呼出し元へ戻す。
    // 生成済み graph・支持範囲・理由は保持し、巻き戻さない。
    fn with_iteration_state<T>(
        &mut self,
        index: usize,
        scope: Scope,
        run: impl FnOnce(&mut Self) -> Result<T, Failure>,
    ) -> Result<T, Failure> {
        let caller = self.graph.active;
        let old_sources = std::mem::take(&mut self.sources);
        let old_completed = std::mem::take(&mut self.completed);
        let old_lexical = self.lexical.clone();
        let old_base = std::mem::replace(&mut self.base, scope);
        self.graph.active = super::call::Context {
            iteration: Some(index),
            ..caller
        };
        let result = run(self);
        self.graph.active = caller;
        self.sources = old_sources;
        self.completed = old_completed;
        self.lexical = old_lexical;
        self.base = old_base;
        result
    }

    /// Admission is selected before any body is executed. Consumers requiring
    /// raw Answer/needed/native provenance keep the recorded route in the caller.
    fn closed_root_eligible(&self, body: ExprId, guard: Option<ExprId>) -> Result<bool, Failure> {
        if guard.is_some()
            || !matches!(
                self.request.kind,
                QuestionKind::Check | QuestionKind::Evaluate
            )
            || self.completing
            || self.finite_universal.is_some()
            || self.graph.active.frame.is_some()
            || self.graph.active.iteration.is_some()
            || self.graph.active.instance.is_some()
            || self.graph.active.case.is_some()
            || self.request.arguments.iter().any(|argument| {
                argument.name.starts_with("bind.")
                    && !matches!(argument.value, Selector::Subject { .. })
            })
        {
            return Ok(false);
        }
        if !matches!(
            self.environment.indexes.inputs.law().exprs()[body].kind,
            ExprKind::Quant { .. }
        ) || !self.environment.ordinary_in_domain(body)?
            || !self
                .environment
                .ordinary_source_eligible(self.graph, body)?
            || self
                .environment
                .universal_quantifier_plan(self.graph, body, &self.bindings)?
                .is_some()
        {
            return Ok(false);
        }
        Ok(true)
    }

    /// The ordinary evaluator has already authenticated every body and the
    /// fixed Domain. Root shape is constructed directly from this private fold;
    /// no arbitrary Graph node or public success tag can enter this producer.
    fn closed_root_answer(
        &mut self,
        params: &[Param],
        body: ExprId,
        progress: &mut delivery::RootProgress,
    ) -> Result<delivery::ClosedAnswer, Failure> {
        let (actual_params, actual_guard, actual_body) = match &self.declaration.signature {
            Signature::View { params, body, .. } => (params, None, *body),
            Signature::Law {
                params,
                guard,
                body,
                ..
            } => (params, *guard, *body),
            _ => return Err(internal!("閉包rootの宣言種別が違う").into()),
        };
        let Selector::Declaration { name } = &self.request.head else {
            return Err(internal!("閉包rootの宣言selectorがない").into());
        };
        if name != &self.declaration.name
            || actual_body != body
            || actual_guard.is_some()
            || actual_params != params
            || params.len() != self.bindings.len()
            || self.graph.requests.get(self.graph.active.request) != Some(self.request)
            || self
                .request
                .arguments
                .iter()
                .filter(|argument| argument.name.starts_with("bind."))
                .count()
                != params.len()
        {
            return Err(internal!("閉包rootのRequest/元宣言/束縛対応が違う").into());
        }
        for (parameter, binding) in params.iter().zip(&self.bindings) {
            if parameter.name != binding.name || parameter.ty.erase() != binding.ty {
                return Err(internal!("閉包rootのparameter署名が違う").into());
            }
            let key = format!("bind.{}", parameter.name);
            let Some(Selector::Subject { snapshot, subject }) = self
                .request
                .arguments
                .iter()
                .find(|argument| argument.name == key)
                .map(|argument| &argument.value)
            else {
                return Err(internal!("閉包rootの束縛にはfull検査が必要").into());
            };
            if !matches!(self.graph.scalar(binding.value)?, Scalar::Subject {
                snapshot: actual_snapshot, subject: actual_subject, ..
            } if actual_snapshot == snapshot && actual_subject == subject)
            {
                return Err(internal!("閉包rootのsubject selectorが違う").into());
            }
        }
        self.tick(Checkpoint::Expression)?;
        self.prepare_source(body)?;
        let closed = self.quantification_closed(body, progress)?;
        progress.closed_body = Some(closed);
        #[cfg(test)]
        data::observe_actual(
            self.declaration.span,
            self.graph.active,
            "delivery_root_fold_closed",
            0,
        );
        // Keep the completed body in caller-owned state until all fallible root
        // work is finished. A Stop here preserves a closed, fully checked prefix.
        let closed = progress
            .closed_body
            .as_ref()
            .expect("completed closed root");
        let ownership = progress.ownership.as_mut().expect("closed root identities");
        let value = closed
            .truth
            .map(|truth| ownership.fresh_value(Scalar::Bool(truth)))
            .transpose()?;
        progress.root_value = value.clone();
        self.control.checkpoint(Checkpoint::Expression)?;
        let status = match (self.request.kind, closed.truth) {
            (_, None) => Decision::Undetermined,
            (QuestionKind::Check, Some(false)) => Decision::Refuted,
            _ => Decision::Established,
        };
        let final_counterexample = if status == Decision::Refuted {
            Some(delivery::Counterexample {
                bindings: self
                    .bindings
                    .iter()
                    .map(|binding| ownership.binding(self.graph, binding))
                    .collect::<Result<_, _>>()?,
                left: value.clone().expect("false root value"),
                right: ownership.fresh_value(Scalar::Bool(true))?,
                facts: closed.support.materialize(self.control)?,
                operator: None,
            })
        } else {
            None
        };
        let mut closed = progress.closed_body.take().expect("sealed closed root");
        if let Some(counterexample) = final_counterexample {
            closed.counterexamples.push(counterexample);
        }
        if status != Decision::Refuted {
            closed.counterexamples.clear();
        }
        Ok(delivery::ClosedAnswer {
            id: self.request.id.clone(),
            status,
            value,
            applicability: "applicable",
            scope: closed.scope,
            reasons: closed.reasons,
            counterexamples: closed.counterexamples,
        })
    }

    fn quantification(&mut self, id: usize) -> Result<Evaluated, Failure> {
        match self.quantification_impl(id, None)? {
            Quantified::Recorded(value) => Ok(value),
            Quantified::Closed(_) => unreachable!("raw quantifier cannot close its Graph"),
        }
    }
    fn quantification_closed(
        &mut self,
        id: usize,
        progress: &mut delivery::RootProgress,
    ) -> Result<delivery::ClosedBody, Failure> {
        match self.quantification_impl(id, Some(progress))? {
            Quantified::Closed(body) => Ok(body),
            Quantified::Recorded(_) => unreachable!("closed root cannot return a Graph receipt"),
        }
    }
    fn quantification_impl(
        &mut self,
        id: usize,
        mut closed: Option<&mut delivery::RootProgress>,
    ) -> Result<Quantified, Failure> {
        let spec =
            super::quantifier::spec(self.environment.indexes.inputs.law(), id, self.control)?;
        let input = spec.domain.map(|domain| self.eval(domain)).transpose()?;
        let source = self
            .sources
            .get(&spec.span)
            .ok_or_else(|| Failure::Internal(internal!("量化元Sourceがない")))?
            .expression;
        let mut children: Vec<_> = input.iter().cloned().collect();
        let mut evidence = Vec::new();
        let mut results = Vec::new();
        let mut scope = input
            .as_ref()
            .map(|input| input.scope.clone())
            .unwrap_or(self.graph.get(source)?.scope.clone());
        let mut domain_support = input
            .as_ref()
            .map(|input| input.support.clone())
            .unwrap_or_default();
        let mut finite = None;
        let mut owners = Vec::new();
        let mut unresolved_reasons = Vec::new();
        let mut prepared_domain = None;
        let members = if let Some(input) = &input {
            // The private ordinary factory consumes only static ordinary inputs.
            // Finite evaluation inside an all-assignment/native context owns a
            // specialized Source and keeps its original Domain certification.
            if self.environment.ordinary_context(self.graph)?
                && matches!(self.graph.get(source)?.rule, Rule::OrdinarySource(_))
            {
                let retained = &mut self.retained_scope;
                let outcome = self.environment.construct_in_domain(
                    self.graph,
                    source,
                    input.evaluation,
                    |_, scope| retained.merge(scope),
                )?;
                if let Some(domain) = outcome {
                    let Scalar::Set { items, .. } = self.graph.scalar(domain.producer)? else {
                        unreachable!()
                    };
                    let items = items.clone();
                    debug_assert_eq!(items.len(), domain.elements_len);
                    prepared_domain = Some(domain.domain);
                    Some(items)
                } else {
                    None
                }
            } else {
                input
                    .value()
                    .map(|value| -> Result<Vec<Scalar>, Failure> {
                        let (Scalar::List { items, .. } | Scalar::Set { items, .. }) =
                            self.graph.scalar(value)?
                        else {
                            return Err(Failure::Internal(internal!("量化域がList/Setでない")));
                        };
                        let normalized = data::set(spec.element.clone(), items, self.control)?;
                        let Scalar::Set { items, .. } = &normalized else {
                            unreachable!()
                        };
                        Ok(items.clone())
                    })
                    .transpose()?
            }
        } else {
            #[cfg(test)]
            let (span, context) = (spec.span, self.graph.active);
            let enumeration = self.environment.owned_type_domain_at(
                self.graph,
                id,
                &self.bindings,
                &mut |_phase, _index| {
                    #[cfg(test)]
                    data::observe_actual(span, context, _phase, _index);
                },
            )?;
            owners = enumeration.owners;
            domain_support = Support::sum(enumeration.support, []);
            scope.merge(&enumeration.scope);
            if enumeration.values.is_none() {
                #[cfg(test)]
                data::observe_actual(spec.span, self.graph.active, "owned_type_missing", 0);
                self.tick(Checkpoint::FiniteIteration)?;
                unresolved_reasons = self.owned_type_reasons(
                    source,
                    &spec.element,
                    enumeration.type_span,
                    enumeration.missing,
                );
                self.retained_scope.merge(&scope);
            }
            enumeration.values
        };
        let mut scratch = None;
        let member_scope = scope.clone();
        if let Some(items) = members {
            let domain = if let Some(domain) = prepared_domain {
                domain
            } else {
                let mut elements = Vec::new();
                for item in &items {
                    self.tick(Checkpoint::FiniteIteration)?;
                    elements.push(
                        self.value(
                            item.clone(),
                            Rule::Construction("domain"),
                            std::iter::once(source)
                                .chain(input.as_ref().map(|input| input.evaluation))
                                .chain(owners.iter().copied())
                                .collect(),
                            domain_support.clone(),
                            member_scope.clone(),
                        )?,
                    );
                    self.tick(Checkpoint::FiniteIteration)?;
                }
                let mut domain_scope = member_scope.clone();
                domain_scope.add_quantifier(spec.descriptor(None, Some(self.graph.active)));
                self.environment
                    .order_quantifier_scope(self.graph, source, &mut domain_scope)?;
                let arguments = std::iter::once(source)
                    .chain(input.as_ref().map(|input| input.evaluation))
                    .chain(owners.iter().copied())
                    .chain(elements.iter().copied())
                    .collect();
                self.push(Node {
                    ty: NodeType::Domain,
                    payload: Some(Payload::Domain {
                        ty: spec.element.clone(),
                        elements,
                    }),
                    rule: Rule::Construction("domain"),
                    arguments,
                    support: domain_support.clone(),
                    evidence: vec![],
                    judgment: None,
                    scope: domain_scope,
                    reasons: vec![],
                })?
            };
            finite = Some(domain);
            scope.add_quantifier(spec.descriptor(finite, Some(self.graph.active)));
            self.environment
                .order_quantifier_scope(self.graph, source, &mut scope)?;
            // Authenticate the inserted fixed Domain before capturing the
            // validation prefix. First-body discoveries must not be replayed
            // after every scratch rollback.
            scratch = if closed.is_some() {
                self.environment.validation_graph_session(self.graph, || {
                    self.environment
                        .validate_at(self.graph, self.graph.get(domain)?, domain.0)
                })?;
                let graph_prefix = self.graph.suffix_checkpoint();
                let validation_prefix = self
                    .environment
                    .validation_checkpoint(graph_prefix.node_len())?;
                let mut ownership = delivery::RegionOwnership::new(&graph_prefix);
                ownership.domain(self.graph, domain)?;
                ownership.scope(self.graph, &scope)?;
                closed.as_deref_mut().expect("closed root").ownership = Some(ownership);
                Some((graph_prefix, validation_prefix))
            } else {
                None
            };
            let prefix_metadata = closed
                .as_ref()
                .map(|_| (self.retained_scope.clone(), self.reasons.clone()));
            for position in 0..items.len() {
                if let Some(progress) = closed.as_deref_mut() {
                    progress
                        .ownership
                        .as_mut()
                        .expect("finite root ownership")
                        .begin_body();
                }

                self.tick(Checkpoint::FiniteIteration)?;
                let index = self.graph.append_iteration_from(
                    source,
                    input.as_ref().map_or(domain, |input| input.evaluation),
                    finite,
                    position,
                )?;
                let evaluated = self.with_iteration_state(index, scope.clone(), |this| {
                    let body = this.eval(spec.body)?;
                    if spec.kind == archsig_input::law::ast::QuantKind::Forall
                        && this.graph.boolean(body.value())? == Some(false)
                    {
                        #[cfg(test)]
                        data::observe_actual(
                            spec.span,
                            this.graph.active,
                            "quant_counterexample",
                            position,
                        );
                        this.tick(Checkpoint::FiniteIteration)?;
                        let arguments = vec![source, domain, body.evaluation];
                        let right = this.value(
                            Scalar::Bool(true),
                            Rule::Construction("evidence"),
                            arguments.clone(),
                            vec![],
                            body.scope.clone(),
                        )?;
                        let bindings = this
                            .environment
                            .quant_bindings(this.graph, this.graph.active)?;
                        let counter_support =
                            Support::sum(vec![], [domain_support.clone(), body.support.clone()]);
                        let counter_facts = counter_support.materialize(this.control)?;
                        evidence.push(this.push(Node {
                            ty: NodeType::Evidence,
                            payload: Some(Payload::Counterexample {
                                bindings,
                                left: body.value().expect("falsebody"),
                                right,
                                facts: counter_facts,
                            }),
                            rule: Rule::Construction("evidence"),
                            arguments,
                            support: counter_support,
                            evidence: vec![],
                            judgment: None,
                            scope: body.scope.clone(),
                            reasons: vec![],
                        })?);
                    }
                    Ok(body)
                });
                let body = evaluated?;
                if let (Some(progress), Some((graph_prefix, validation_prefix))) =
                    (closed.as_deref_mut(), scratch.as_mut())
                {
                    let (prefix_scope, prefix_reasons) =
                        prefix_metadata.as_ref().expect("closed prefix metadata");
                    let fold = &mut progress.fold;
                    let ownership = progress.ownership.as_mut().expect("finite root ownership");
                    // Every fallible close step precedes discard. A stopped
                    // close leaves this one body as the recorded tail.
                    let owned =
                        ownership.close_body(self.environment, self.graph, &body, &evidence)?;
                    let committed = ownership.scope(self.graph, &self.retained_scope)?;
                    let reasons = &self.reasons[prefix_reasons.len()..];
                    let committed_reasons = reasons
                        .iter()
                        .map(|reason| ownership.reason(reason))
                        .collect::<Result<_, _>>()?;
                    drop(body);
                    self.graph.discard_suffix(graph_prefix)?;
                    fold.retain_committed(committed, committed_reasons);
                    fold.consume(owned);
                    self.retained_scope = prefix_scope.clone();
                    self.reasons.clone_from(&prefix_reasons);
                    evidence.clear();
                    if !self.environment.rollback_validation(validation_prefix)? {
                        self.environment.validation_graph_session(self.graph, || {
                            self.environment.validate_at(
                                self.graph,
                                self.graph.get(domain)?,
                                domain.0,
                            )
                        })?;
                        *validation_prefix = self
                            .environment
                            .validation_checkpoint(graph_prefix.node_len())?;
                    }
                    #[cfg(test)]
                    data::observe_actual(
                        spec.span,
                        self.graph.active,
                        "delivery_body_closed",
                        position,
                    );
                } else {
                    results.push(self.graph.boolean(body.value())?);
                    children.push(body);
                }
                self.tick(Checkpoint::FiniteIteration)?;
            }
        } else {
            scope.add_quantifier(spec.descriptor(None, Some(self.graph.active)));
            self.environment
                .order_quantifier_scope(self.graph, source, &mut scope)?;
        }
        if let Some(progress) = closed {
            let fold = &mut progress.fold;
            // The input participates in conditions but is not a body result.
            for input in &children {
                fold.observe_condition(
                    input
                        .reasons
                        .iter()
                        .any(|r| matches!(r.kind, ReasonKind::ConditionFailed { .. })),
                    self.environment
                        .evaluation_condition_pending(self.graph, input.evaluation)?,
                );
            }
            let ownership = progress.ownership.get_or_insert_with(|| {
                delivery::RegionOwnership::new(&self.graph.suffix_checkpoint())
            });
            let root_reasons: Vec<_> = unresolved_reasons
                .iter()
                .chain(children.iter().flat_map(|child| child.reasons.iter()))
                .cloned()
                .collect();
            let root_reasons = root_reasons
                .iter()
                .map(|reason| ownership.reason(reason))
                .collect::<Result<_, _>>()?;
            fold.retain_root(
                ownership.scope(self.graph, &scope)?,
                domain_support.materialize(self.control)?.into(),
                root_reasons,
            );
            let known = fold.truth(spec.kind, finite.is_some(), self.control)?;
            let result = std::mem::take(fold).seal(known);
            return Ok(Quantified::Closed(result));
        }
        let failed = children.iter().any(|a| {
            a.reasons
                .iter()
                .any(|r| matches!(r.kind, ReasonKind::ConditionFailed { .. }))
        });
        let mut pending = false;
        for child in &children {
            pending |= self
                .environment
                .evaluation_condition_pending(self.graph, child.evaluation)?;
        }
        let known = if finite.is_some() && !failed && !pending {
            super::quantifier::reduce(spec.kind, &results, self.control)?
        } else {
            None
        };
        let mut factors = vec![domain_support.clone()];
        for child in &children {
            self.tick(Checkpoint::FiniteIteration)?;
            scope.merge(&child.scope);
            factors.push(child.support.clone());
        }
        let support = Support::sum(vec![], factors);
        if matches!(
            (spec.kind, known),
            (archsig_input::law::ast::QuantKind::Forall, Some(true))
                | (archsig_input::law::ast::QuantKind::Exists, Some(false))
        ) {
            let domain = finite.expect("既知量化域");
            let mut instances = Vec::new();
            self.tick(Checkpoint::FiniteIteration)?;
            for body in &children[usize::from(input.is_some())..] {
                self.tick(Checkpoint::FiniteIteration)?;
                instances.push(body.evaluation);
                self.tick(Checkpoint::FiniteIteration)?;
            }
            let arguments = std::iter::once(source)
                .chain([domain])
                .chain(instances.iter().copied())
                .collect();
            evidence.push(self.push(Node {
                ty: NodeType::Evidence,
                payload: Some(Payload::FiniteExhaustion {
                    domain,
                    checked: instances.len(),
                    instances,
                }),
                rule: Rule::Construction("evidence"),
                arguments,
                support: support.clone(),
                evidence: vec![],
                judgment: None,
                scope: scope.clone(),
                reasons: vec![],
            })?);
        }
        let partial_evidence = if known.is_none() {
            evidence.clone()
        } else {
            vec![]
        };
        if let Some(source_handle) = self.sources.get_mut(&spec.span)
            && matches!(self.graph.get(source)?.rule, Rule::OrdinarySource(_))
        {
            source_handle.scope.merge(&scope);
            source_handle.condition_failed = failed;
            source_handle.condition_pending = pending;
        }
        let value = if let Some(known) = known {
            Some(
                self.push(Node {
                    ty: NodeType::Value(Type::Bool),
                    payload: Some(Payload::scalar(Scalar::Bool(known))),
                    rule: Rule::Input {
                        kind: "law",
                        location: Location::Law { span: spec.span },
                    },
                    arguments: finite
                        .filter(|_| input.is_none())
                        .into_iter()
                        .chain(children.iter().map(|c| c.evaluation))
                        .collect(),
                    support,
                    evidence,
                    judgment: None,
                    scope,
                    reasons: vec![],
                })?,
            )
        } else {
            None
        };
        let committed_reasons = unresolved_reasons.clone();
        let result = self.finish_with_evidence(
            spec.span,
            Type::Bool,
            value,
            children,
            domain_support,
            None,
            None,
            None,
            unresolved_reasons,
            partial_evidence,
        );
        if result.is_ok() {
            self.reasons.extend(committed_reasons);
        }
        result.map(Quantified::Recorded)
    }
    fn comprehension(
        &mut self,
        domain: usize,
        elem: usize,
        filter: Option<usize>,
        span: (usize, usize),
        ty: Type,
    ) -> Result<Evaluated, Failure> {
        let input = self.eval(domain)?;
        let source = self
            .sources
            .get(&span)
            .ok_or_else(|| Failure::Internal(internal!("内包元Sourceがない")))?
            .expression;
        let ordinary = matches!(self.graph.get(source)?.rule, Rule::OrdinarySource(_));
        let mut children = vec![input.clone()];
        let Some(value) = input.value() else {
            return if ordinary {
                self.commit_ordinary(None, span, source, children)
            } else {
                self.lexical_result(span, ty, None, children)
            };
        };
        let finite = if ordinary {
            let retained = &mut self.retained_scope;
            self.environment
                .construct_in_domain(self.graph, source, input.evaluation, |_, scope| {
                    retained.merge(scope)
                })?
                .map(|domain| domain.domain)
        } else {
            None
        };
        if finite.is_none() && ordinary {
            return self.commit_ordinary(None, span, source, children);
        }
        let positions =
            data::comprehension_positions(self.graph.scalar(value)?, &ty, self.control)?;
        let mut values = Vec::new();
        let mut known = true;
        for position in positions {
            #[cfg(test)]
            data::observe_actual(span, self.graph.active, "comprehension_iteration", position);
            self.tick(Checkpoint::FiniteIteration)?;
            let index =
                self.graph
                    .append_iteration_from(source, input.evaluation, finite, position)?;
            let result = self.with_iteration_state(index, input.scope.clone(), |this| {
                let condition = if let Some(filter) = filter {
                    let evaluated = this.eval(filter)?;
                    let condition = this.graph.boolean(evaluated.value())?;
                    children.push(evaluated);
                    condition
                } else {
                    Some(true)
                };
                match condition {
                    Some(true) => {
                        let evaluated = this.eval(elem)?;
                        if !ordinary {
                            if let Some(value) = evaluated.value() {
                                values.push(this.graph.scalar(value)?.clone());
                            } else {
                                known = false;
                            }
                        }
                        children.push(evaluated);
                    }
                    Some(false) => {}
                    None => {
                        if !ordinary {
                            known = false;
                        }
                    }
                }
                Ok(())
            });
            result?;
            self.tick(Checkpoint::FiniteIteration)?;
        }
        if ordinary {
            return self.commit_ordinary(None, span, source, children);
        }
        let value = if known {
            #[cfg(test)]
            let previous = data::evaluation_context(Some((span, self.graph.active)));
            let constructed = data::comprehension_value(&ty, values, self.control);
            #[cfg(test)]
            data::evaluation_context(previous);
            Some(constructed?)
        } else {
            None
        };
        self.lexical_result(span, ty, value, children)
    }
    fn composite(
        &mut self,
        id: ExprId,
        span: (usize, usize),
        ty: Type,
    ) -> Result<Evaluated, Failure> {
        let children = self
            .environment
            .composite_children(id)?
            .ok_or_else(|| self.unsupported(span, "数値組・射影・rat 以外の構成"))?;
        let mut evaluated = Vec::new();
        for child in children {
            self.tick(Checkpoint::FiniteIteration)?;
            evaluated.push(self.eval(child)?);
            self.tick(Checkpoint::FiniteIteration)?;
        }
        self.composite_from_evaluated(id, span, ty, evaluated)
    }
    fn composite_from_evaluated(
        &mut self,
        id: ExprId,
        span: (usize, usize),
        ty: Type,
        evaluated: Vec<Evaluated>,
    ) -> Result<Evaluated, Failure> {
        let mut arguments = Vec::new();
        let mut values = Vec::new();
        let mut known = true;
        let mut scope = self.base.clone();
        let mut support = Vec::new();
        for child in &evaluated {
            scope.merge(&child.scope);
            support.push(child.support.clone());
            if let Some(value) = child.value() {
                arguments.push(value);
                let original = self.graph.scalar(value)?;
                let copied = original.clone();
                #[cfg(test)]
                if let (Scalar::Map { pairs: a, .. }, Scalar::Map { pairs: b, .. }) =
                    (original, &copied)
                {
                    data::observe_actual(
                        span,
                        self.graph.active,
                        "map_composite_copy",
                        usize::from(a.as_ptr() != b.as_ptr()),
                    );
                }
                values.push(copied);
            } else {
                known = false;
            }
        }
        let support = Support::sum(vec![], support);
        if self.environment.is_path(id)? {
            return self.path_construct(id, span, ty, evaluated, values, known);
        }
        let mut reasons = Vec::new();
        let failed = evaluated.iter().any(|a| {
            a.reasons
                .iter()
                .any(|r| matches!(r.kind, ReasonKind::ConditionFailed { .. }))
        });
        if failed {
            return self.lexical_result(span, ty, None, evaluated);
        }
        let value = if known {
            #[cfg(test)]
            let previous = data::evaluation_context(Some((span, self.graph.active)));
            let constructed = self.environment.composite_value(id, &values);
            #[cfg(test)]
            data::evaluation_context(previous);
            if let Some(value) = constructed? {
                Some(self.value(
                    value,
                    Rule::Input {
                        kind: "law",
                        location: Location::Law { span },
                    },
                    arguments,
                    support,
                    scope,
                )?)
            } else {
                #[cfg(test)]
                data::observe_actual(span, self.graph.active, "map_condition", 0);
                self.tick(Checkpoint::FiniteIteration)?;
                let source = self
                    .sources
                    .get(&span)
                    .ok_or_else(|| Failure::Internal(internal!("Map適用の元Sourceがない")))?
                    .expression;
                let children: Vec<_> = evaluated.iter().map(|e| e.evaluation).collect();
                let condition = self
                    .environment
                    .map_condition(self.graph, source, &children, self.graph.nodes.len())?
                    .ok_or_else(|| {
                        Failure::Internal(internal!("値のない既知構成に反証済み条件がない"))
                    })?;
                let edges = vec![source, children[0], children[1]];
                let actual = self.value(
                    condition.actual,
                    Rule::Construction("evaluation"),
                    edges.clone(),
                    condition.support.clone(),
                    condition.scope.clone(),
                )?;
                #[cfg(test)]
                data::observe_actual(span, self.graph.active, "map_condition", 1);
                self.tick(Checkpoint::FiniteIteration)?;
                let required = self.value(
                    condition.required,
                    Rule::Construction("domain"),
                    edges.clone(),
                    condition.support.clone(),
                    condition.scope.clone(),
                )?;
                let evidence = self.push(Node {
                    ty: NodeType::Evidence,
                    payload: Some(Payload::Counterexample {
                        bindings: condition.bindings,
                        left: actual,
                        right: required,
                        facts: condition.support.clone(),
                    }),
                    rule: Rule::Construction("evidence"),
                    arguments: edges.iter().copied().chain([actual, required]).collect(),
                    support: condition.support.clone().into(),
                    scope: condition.scope.clone(),
                    evidence: vec![],
                    judgment: None,
                    reasons: vec![],
                })?;
                let proposition = self.push(Node {
                    ty: NodeType::Proposition,
                    payload: Some(Payload::MapDomainCondition {
                        left: actual,
                        right: required,
                    }),
                    rule: Rule::Construction("proposition"),
                    arguments: edges
                        .into_iter()
                        .chain([actual, required, evidence])
                        .collect(),
                    support: condition.support.into(),
                    scope: condition.scope,
                    evidence: vec![evidence],
                    judgment: Some(Judgment {
                        status: Decision::Refuted,
                        evidence: vec![evidence],
                        reasons: vec![],
                    }),
                    reasons: vec![],
                })?;
                reasons.push(Reason {
                    kind: ReasonKind::ConditionFailed {
                        condition: proposition,
                        construction: "evaluation",
                    },
                    request: self.request.id.clone(),
                    dependencies: vec![source],
                    missing: vec![],
                    location: Some(Location::Law { span }),
                });
                None
            }
        } else {
            let children: Vec<_> = evaluated.iter().collect();
            self.affine_constant(span, &ty, &children)?
        };
        self.finish_with_reasons(
            span,
            ty,
            value,
            evaluated,
            vec![],
            None,
            None,
            None,
            reasons,
        )
    }
    fn call(
        &mut self,
        id: ExprId,
        args: &[ExprId],
        span: (usize, usize),
        ty: Type,
    ) -> Result<Evaluated, Failure> {
        let declaration = self
            .environment
            .named_view(id)?
            .ok_or_else(|| Failure::Internal(internal!("named view targetがない")))?;
        let Signature::View { params, body, .. } = &declaration.signature else {
            unreachable!()
        };
        let mut arguments = Vec::new();
        for &arg in args {
            self.tick(Checkpoint::FiniteIteration)?;
            arguments.push(self.eval(arg)?);
        }
        #[cfg(test)]
        data::observe_actual(
            span,
            self.graph.active,
            "call_arguments_complete",
            arguments.len(),
        );
        let owned = self.environment.owns_call(id)?;
        let values = if owned {
            arguments
                .iter()
                .map(|a| {
                    self.environment
                        .owned_call_argument(self.graph, a.evaluation)
                })
                .collect::<Result<Vec<_>, _>>()?
        } else {
            vec![]
        };
        let mut pending = false;
        for argument in &arguments {
            pending |= self
                .environment
                .evaluation_condition_pending(self.graph, argument.evaluation)?;
        }
        let mut checks = if arguments.iter().any(|a| {
            a.reasons
                .iter()
                .any(|r| matches!(r.kind, ReasonKind::ConditionFailed { .. }))
        }) {
            super::environment::owned_call::Checks {
                blocked: true,
                ..Default::default()
            }
        } else {
            self.environment
                .owned_call_checks_at(self.graph, declaration, &values, None, span)?
        };
        checks.blocked |= pending;
        if owned {
            #[cfg(test)]
            data::observe_actual(span, self.graph.active, "owned_call_parameter", 0);
            self.tick(Checkpoint::FiniteIteration)?;
        }
        if checks.failure.is_some() || checks.blocked {
            return self.owned_call_finish(span, ty, arguments, None, checks);
        }
        let source = self
            .sources
            .get(&span)
            .ok_or_else(|| Failure::Internal(internal!("call Sourceがない")))?
            .clone();
        let caller = self.graph.active;
        let frame = self.graph.frames.len();
        self.graph.append_frame(super::call::Frame {
            caller,
            source: source.expression,
            arguments: arguments.iter().map(|a| a.evaluation).collect(),
        });
        let old_bindings = std::mem::take(&mut self.bindings);
        let old_formal = std::mem::take(&mut self.formal);
        let old_lexical = std::mem::take(&mut self.lexical);
        let old_sources = std::mem::take(&mut self.sources);
        let old_completed = std::mem::take(&mut self.completed);
        let old_base = std::mem::replace(&mut self.base, source.scope.clone());
        self.base.readings.insert(declaration.reading.clone());
        let old_declaration = std::mem::replace(&mut self.declaration, declaration);
        self.graph.active = super::call::Context {
            request: caller.request,
            frame: Some(frame),
            iteration: None,
            instance: caller.instance,
            case: caller.case,
        };
        for (parameter, argument) in params.iter().zip(&arguments) {
            self.formal.insert(parameter.name.clone(), argument.clone());
            if let Some(value) = argument.value() {
                self.bindings.push(Binding {
                    name: parameter.name.clone(),
                    ty: parameter.ty.erase(),
                    value,
                });
            }
        }
        let result = self.eval(*body);
        self.graph.active = caller;
        self.bindings = old_bindings;
        self.formal = old_formal;
        self.lexical = old_lexical;
        self.sources = old_sources;
        self.completed = old_completed;
        self.base = old_base;
        self.declaration = old_declaration;
        let body = result?;
        self.tick(Checkpoint::FiniteIteration)?;
        let known = body
            .value()
            .map(|v| self.graph.scalar(v).cloned())
            .transpose()?;
        let partial = if owned {
            Some(
                self.environment
                    .owned_call_argument(self.graph, body.evaluation)?,
            )
        } else {
            None
        };
        let checks = self.environment.owned_call_checks_at(
            self.graph,
            declaration,
            &values,
            partial.as_ref(),
            span,
        )?;
        arguments.push(body);
        if owned {
            self.owned_call_finish(span, ty, arguments, known, checks)
        } else {
            self.lexical_result(span, ty, known, arguments)
        }
    }
    // let/if の新しい値は元の子 Evaluation から構成する。値がない子も保持し、
    // その Evaluation を通常 Scalar として消費しない。
    fn lexical_result(
        &mut self,
        span: (usize, usize),
        ty: Type,
        known: Option<Scalar>,
        children: Vec<Evaluated>,
    ) -> Result<Evaluated, Failure> {
        let mut scope = self.base.clone();
        let mut support = Vec::new();
        let mut arguments = Vec::new();
        for child in &children {
            self.tick(Checkpoint::FiniteIteration)?;
            scope.merge(&child.scope);
            support.push(child.support.clone());
            arguments.push(child.evaluation);
            self.tick(Checkpoint::FiniteIteration)?;
        }
        let support = Support::sum(vec![], support);
        let source = self.source(span, ty.clone())?;
        let failed = source.condition_pending
            || self
                .environment
                .evaluation_child_reasons(
                    self.graph,
                    source.expression,
                    &children.iter().map(|c| c.evaluation).collect::<Vec<_>>(),
                )?
                .iter()
                .any(|r| matches!(r.kind, ReasonKind::ConditionFailed { .. }));
        let value = if let Some(known) = known.filter(|_| !failed) {
            Some(self.value(
                known,
                Rule::Input {
                    kind: "law",
                    location: Location::Law { span },
                },
                arguments,
                support,
                scope,
            )?)
        } else {
            None
        };
        self.finish(span, ty, value, children, vec![], None, None, None)
    }
    fn alias_result(
        &mut self,
        span: (usize, usize),
        value: Option<NodeRef>,
        children: Vec<Evaluated>,
    ) -> Result<Evaluated, Failure> {
        let source = self
            .sources
            .get(&span)
            .ok_or_else(|| Failure::Internal(internal!("aliasの元Sourceがない")))?
            .expression;
        if !matches!(self.graph.get(source)?.rule, Rule::OrdinarySource(_)) {
            let NodeType::Expression(ty) = &self.graph.get(source)?.ty else {
                return Err(Failure::Internal(internal!("aliasの元型がない")));
            };
            let support = if children.is_empty() {
                value
                    .map(|r| self.graph.get(r).map(|node| node.support.clone()))
                    .transpose()?
                    .unwrap_or_default()
            } else {
                Support::default()
            };
            return self.finish(span, ty.clone(), value, children, support, None, None, None);
        }
        let refs = children
            .iter()
            .map(|child| child.evaluation)
            .collect::<Vec<_>>();
        let node = self.environment.alias_evaluation_node(
            self.graph,
            source,
            &refs,
            value,
            self.graph.nodes.len(),
        )?;
        let scope = node.scope.clone();
        let support = node.support.clone();
        let reasons = node.reasons.clone();
        let retained = &mut self.retained_scope;
        let registry = &mut self.reasons;
        let evaluation = self.graph.push_with_metadata(node, |_| {
            retained.merge(&scope);
            registry.extend(reasons.iter().cloned());
        })?;
        Ok(Evaluated {
            expression: source,
            evaluation,
            runtime_value: RuntimeValue::from_recorded(self.graph, value)?,
            scope,
            support,
            reasons,
            comparison: None,
            residual: None,
        })
    }

    fn field_source(&mut self, span: (usize, usize), ty: Type) -> Result<SourceHandle, Failure> {
        if !self.environment.ordinary_context(self.graph)? {
            return self.source(span, ty);
        }
        if let Some(source) = self.sources.get(&span) {
            self.graph
                .expect(source.expression, &NodeType::Expression(ty))?;
            return Ok(source.clone());
        }
        let mut node =
            self.environment
                .ordinary_source_at(self.graph, span, &ty, &self.bindings)?;
        self.reuse_scope_if_exact(&mut node.scope);
        let scope = node.scope.clone();
        let retained = &mut self.retained_scope;
        let cache = &mut self.sources;
        self.graph.push_with_metadata(node, |expression| {
            retained.merge(&scope);
            cache.insert(
                span,
                SourceHandle {
                    expression,
                    scope,
                    known_value: None,
                    missing: None,
                    condition_failed: false,
                    condition_pending: false,
                },
            );
        })?;
        self.sources
            .get(&span)
            .cloned()
            .ok_or_else(|| Failure::Internal(internal!("fieldのSource commit結果がない")))
    }

    fn field_from_actual_base(
        &mut self,
        base: Evaluated,
        span: (usize, usize),
    ) -> Result<Evaluated, Failure> {
        let source = self
            .sources
            .get(&span)
            .ok_or_else(|| Failure::Internal(internal!("fieldの元Sourceがない")))?
            .expression;
        let origin =
            if matches!(self.graph.get(source)?.rule, Rule::FieldSource(_)) {
                *self.graph.get(source)?.arguments.first().ok_or_else(|| {
                    Failure::Internal(internal!("field readのstatic Originがない"))
                })?
            } else {
                source
            };
        let retained = &mut self.retained_scope;
        let mut plan = self.environment.field_read_observation(
            self.graph,
            origin,
            base.evaluation,
            self.graph.nodes.len(),
            |scope, _| retained.merge(scope),
        )?;
        self.reuse_scope_if_exact(&mut plan.scope);
        self.reuse_scope_if_exact(&mut plan.scalar_scope);
        if plan.position.is_some() {
            let node = self.environment.field_read_source_node(self.graph, &plan)?;
            let environment = self.environment;
            let reasons = &mut self.reasons;
            let sources = &mut self.sources;
            self.graph.push_with_metadata(node, |read_source| {
                environment.field_bind_read_source(&mut plan, read_source);
                // 入力Origin nodeは不変。後続の既存partial/completion consumerには
                // この実readを示す同spanのcarrierを渡す。
                if let Some(handle) = sources.get_mut(&span) {
                    handle.expression = read_source;
                    handle.scope = plan.scope.clone();
                    handle.missing = plan
                        .reasons
                        .iter()
                        .find(|reason| {
                            reason.kind == ReasonKind::Missing
                                && reason.dependencies == [read_source]
                        })
                        .cloned();
                }
                reasons.extend(plan.reasons.iter().cloned());
            })?;
            #[cfg(test)]
            data::observe_actual(span, self.graph.active, "field_read", 0);
        }
        self.environment.resolve_field_read(self.graph, &mut plan)?;
        let value = if let Some(reference) = plan.reused {
            Some(reference)
        } else if let Some(node) = self.environment.field_value_node(&plan) {
            let scope = node.scope.clone();
            let retained = &mut self.retained_scope;
            Some(
                self.graph
                    .push_with_metadata(node, |_| retained.merge(&scope))?,
            )
        } else {
            None
        };
        let node = self
            .environment
            .field_evaluation_node(self.graph, &plan, value)?;
        let result = &mut None;
        let retained = &mut self.retained_scope;
        let reasons = &mut self.reasons;
        let runtime_value = RuntimeValue::from_recorded(self.graph, value)?;
        self.graph.push_with_metadata(node, |evaluation| {
            let evaluated = Evaluated {
                expression: plan.source,
                evaluation,
                runtime_value,
                scope: plan.scope,
                support: plan.support,
                reasons: plan.reasons,
                comparison: None,
                residual: None,
            };
            retained.merge(&evaluated.scope);
            reasons.extend(evaluated.reasons.iter().cloned());
            *result = Some(evaluated);
        })?;
        result
            .take()
            .ok_or_else(|| Failure::Internal(internal!("fieldのEvaluation commit結果がない")))
    }

    fn field(
        &mut self,
        base: Evaluated,
        name: &archsig_common::names::QualifiedName,
        span: (usize, usize),
        chain: bool,
    ) -> Result<Evaluated, Failure> {
        if self.sources.get(&span).is_some_and(|source| {
            matches!(
                self.graph.get(source.expression).map(|node| &node.rule),
                Ok(Rule::OrdinarySource(_) | Rule::FieldSource(_))
            )
        }) {
            return self.field_from_actual_base(base, span);
        }
        let Some(reference) = base.value() else {
            if self
                .environment
                .evaluation_condition_pending(self.graph, base.evaluation)?
                || base
                    .reasons
                    .iter()
                    .any(|r| matches!(r.kind, ReasonKind::ConditionFailed { .. }))
            {
                let source = self
                    .sources
                    .get(&span)
                    .ok_or_else(|| Failure::Internal(internal!("失敗fieldの元Sourceがない")))?;
                let NodeType::Expression(ty) = &self.graph.get(source.expression)?.ty else {
                    return Err(Failure::Internal(internal!("失敗fieldの元Source型がない")));
                };
                let ty = ty.clone();
                return self.lexical_result(span, ty, None, vec![base]);
            }
            return Err(self.unsupported(span, "未確定の参照からの field 読取り"));
        };
        let Scalar::Subject {
            snapshot,
            subject,
            entity,
        } = self.graph.scalar(reference)?
        else {
            return Err(self.unsupported(span, "原始 Ref 以外の field 読取り"));
        };
        let (snapshot, subject, entity) = (snapshot.clone(), subject.clone(), entity.clone());
        let s = self.environment.indexes.subject(&snapshot, &subject)?;
        if s.ty != entity {
            return Err(Failure::Internal(internal!("field owner 型が合わない")));
        }
        if name.owner() != Some(entity.as_str()) {
            return Err(Failure::Internal(internal!("field owner 型が合わない")));
        }
        let field =
            self.environment
                .indexes
                .field(&self.environment.state, &s.snapshot, &s.id, name)?;
        if !matches!(field.ty, Type::Bool | Type::Ref(_) | Type::Owned(_, _))
            && !data::supported(
                &field.ty.erase(),
                self.environment.indexes.inputs.law(),
                self.control,
            )?
        {
            return Err(self.unsupported(span, "Z/Bool/Ref 以外の原始 slot 評価"));
        }
        let fact = Fact::from(archsig_input::archmap::FactData {
            snapshot,
            subject,
            field: Some(field.name.clone()),
            atom: None,
        });
        if let Some(assigned) = self.environment.state.architecture_value_reference(&fact) {
            let support = self.graph.get(assigned)?.support.clone();
            return self.finish(
                span,
                field.ty.erase(),
                Some(assigned),
                vec![base],
                support,
                None,
                None,
                None,
            );
        }
        if let Some((value, known_fact)) = self.environment.object_field_value(&fact)? {
            let analysis = self
                .environment
                .analyze_source(self.graph, span, &self.bindings)?;
            let scope = analysis
                .scalar_scope
                .ok_or_else(|| Failure::Internal(internal!("対象fieldの値Scopeがない")))?;
            let mut arguments = vec![reference];
            let rule = if chain {
                arguments.push(
                    self.sources
                        .get(&span)
                        .ok_or_else(|| Failure::Internal(internal!("対象fieldの元出現がない")))?
                        .expression,
                );
                Rule::Input {
                    kind: "law",
                    location: Location::Law { span },
                }
            } else {
                Rule::Construction("object_field")
            };
            let value = self.value(value, rule, arguments, vec![known_fact.clone()], scope)?;
            return self.finish(
                span,
                field.ty.erase(),
                Some(value),
                vec![base],
                vec![known_fact],
                None,
                None,
                None,
            );
        }
        if matches!(field.slot, Slot::Missing)
            && let Some(assigned) = self.environment.completion_slot(self.graph, &fact)?
        {
            let source = self
                .sources
                .get(&span)
                .ok_or_else(|| Failure::Internal(internal!("補完fieldの元Sourceがない")))?
                .expression;
            let analysis = self
                .environment
                .analyze_source(self.graph, span, &self.bindings)?;
            let scope = analysis
                .scalar_scope
                .ok_or_else(|| Failure::Internal(internal!("補完fieldの値Scopeがない")))?;
            let value = self.value(
                self.graph.scalar(assigned)?.clone(),
                Rule::Input {
                    kind: "law",
                    location: Location::Law { span },
                },
                vec![source, reference, assigned],
                vec![],
                scope,
            )?;
            return self.finish(
                span,
                field.ty.erase(),
                Some(value),
                vec![base],
                vec![],
                Some(fact),
                None,
                None,
            );
        }
        match &field.slot {
            Slot::Known {
                atom,
                origin,
                pointer,
                ..
            } => {
                let value = self
                    .environment
                    .indexes
                    .observed_scalar(field, self.control)?
                    .ok_or_else(|| self.unsupported(span, "Z/Bool/Ref 以外の原始値読取り"))?;
                let mut fact = fact;
                fact.atom = Some(atom.clone());
                let mut scope = self.base.clone();
                scope.merge(&self.environment.indexes.scope(
                    s,
                    &self.declaration.reading,
                    Some(origin),
                )?);
                let mut arguments = vec![reference];
                if chain {
                    // chain の中間参照も、同じ slot を読む別出現の producer で
                    // 置き換えられないよう、その原出現の Source を保持する。
                    arguments.push(
                        self.sources
                            .get(&span)
                            .ok_or_else(|| {
                                Failure::Internal(internal!("chain fieldの元Sourceがない"))
                            })?
                            .expression,
                    );
                }
                let rule = if chain {
                    // 原出現をRuleにも固定し、Source辺を消して通常Atomの
                    // 検査経路へ移ることを防ぐ。支持は実際の終端Atomを保つ。
                    Rule::Input {
                        kind: "law",
                        location: Location::Law { span },
                    }
                } else {
                    Rule::Input {
                        kind: "atom",
                        location: Location::ArchMap {
                            pointer: pointer.clone(),
                            span: None,
                        },
                    }
                };
                let r = self.value(value, rule, arguments, vec![fact.clone()], scope)?;
                self.finish(
                    span,
                    field.ty.erase(),
                    Some(r),
                    vec![base],
                    vec![fact],
                    None,
                    None,
                    None,
                )
            }
            Slot::Missing => self.finish(
                span,
                field.ty.erase(),
                None,
                vec![base],
                vec![],
                Some(fact),
                None,
                None,
            ),
        }
    }
    fn transform_expression(
        &mut self,
        operation: TransformOp,
        operands: Vec<NodeRef>,
        scope: Scope,
    ) -> Result<NodeRef, Failure> {
        let mut arguments = Vec::new();
        for &operand in &operands {
            self.tick(Checkpoint::FiniteIteration)?;
            arguments.push(operand);
            self.tick(Checkpoint::FiniteIteration)?;
        }
        for binding in &self.bindings {
            self.control.checkpoint(Checkpoint::FiniteIteration)?;
            arguments.push(binding.value);
            self.control.checkpoint(Checkpoint::FiniteIteration)?;
        }
        self.push(Node {
            ty: NodeType::Expression(Type::Bool),
            payload: Some(Payload::Transform {
                operation,
                operands,
                bindings: self.bindings.clone(),
            }),
            rule: Rule::Construction("expression"),
            arguments,
            support: vec![].into(),
            evidence: vec![],
            judgment: None,
            scope,
            reasons: vec![],
        })
    }
    // 原 guard/body の Source を native not/and で結ぶ。架空の AST span は作らない。
    fn conditional_expression(
        &mut self,
        guard: &Evaluated,
        body: &Evaluated,
    ) -> Result<NodeRef, Failure> {
        let not_body =
            self.transform_expression(TransformOp::Not, vec![body.expression], body.scope.clone())?;
        // Transform operands are guard then not(body); preserve that occurrence order.
        // The Law application retains its separate body-then-guard context.
        let mut scope = guard.scope.clone();
        scope.merge(&body.scope);
        let violation = self.transform_expression(
            TransformOp::And,
            vec![guard.expression, not_body],
            scope.clone(),
        )?;
        self.transform_expression(TransformOp::Not, vec![violation], scope)
    }
    fn push_law_evaluation(&mut self, node: Node) -> Result<NodeRef, Failure> {
        self.environment.validate(self.graph, &node)?;
        let scope = node.scope.clone();
        let retained = &mut self.retained_scope;
        let completed = &mut self.answer_evaluation;
        // 検査済みの適用評価を append と同時に保持し、post 停止でも生 body に戻さない。
        Ok(self.graph.push_with_metadata(node, |reference| {
            retained.merge(&scope);
            *completed = Some(reference);
        })?)
    }
    /// Only the live evaluator can finish its own ordinary root. Raw Graph callers
    /// keep Environment::validate_answer; this is not a validation-cache success.
    fn finish_internal_answer(&self, answer: &Answer) -> Result<bool, Failure> {
        // Eligibility precedes strict explicit-selector correspondence. A native
        // object/finite row legitimately has additional bindings outside bind.*.
        if !matches!(
            self.request.kind,
            QuestionKind::Check | QuestionKind::Evaluate
        ) || !self.environment.ordinary_answer_context()
        {
            return Ok(false);
        }
        let (Signature::View { params, body, .. }
        | Signature::Law {
            params,
            body,
            guard: None,
            ..
        }) = &self.declaration.signature
        else {
            return Ok(false);
        };
        if self.completing
            || self.graph.active.frame.is_some()
            || self.graph.active.iteration.is_some()
            || self.graph.active.instance.is_some()
            || self.graph.active.case.is_some()
            || self.finite_universal.is_some()
        {
            return Ok(false);
        }
        let Some(root) = self.completed.get(body) else {
            return Ok(false);
        };
        let source = self.graph.get(root.expression)?;
        let span = self.environment.indexes.inputs.law().exprs()[*body].span;
        if self.sources.get(&span).map(|source| source.expression) != Some(root.expression) {
            return Ok(false);
        }
        if !matches!(source.rule, Rule::OrdinarySource(_)) {
            return Ok(false);
        }
        let node = self.graph.get(root.evaluation)?;
        if !matches!(
            node.rule,
            Rule::Construction("ordinary_evaluation" | "field_evaluation" | "evaluation")
        ) {
            return Ok(false);
        }
        // This correspondence is established from the evaluator's private completed
        // outcome, never by trusting a tag on an arbitrary caller-provided Graph.
        if answer.id != self.request.id
            || answer.outputs.get("evaluation") != Some(&root.evaluation)
            || self.graph.requests.get(self.graph.active.request) != Some(self.request)
            || self.graph.context_at(root.evaluation.0) != self.graph.active
            || self.graph.context_at(root.expression.0) != self.graph.active
        {
            return Err(internal!("内部Answerの元Request/root対応が違う").into());
        }
        let Selector::Declaration { name } = &self.request.head else {
            return Err(internal!("内部Answerの宣言selectorがない").into());
        };
        if name != &self.declaration.name
            || params.len() != self.bindings.len()
            || self
                .request
                .arguments
                .iter()
                .filter(|argument| argument.name.starts_with("bind."))
                .count()
                != params.len()
        {
            return Err(internal!("内部Answerの元宣言/束縛数が違う").into());
        }
        let Some(Payload::Evaluation {
            expression,
            bindings,
            value,
            ..
        }) = &node.payload
        else {
            return Err(internal!("内部Answer rootがEvaluationでない").into());
        };
        if *expression != root.expression || bindings != &self.bindings || *value != root.value() {
            return Err(internal!("内部Answer rootが完成済みOutcomeと違う").into());
        }
        for (parameter, binding) in params.iter().zip(&self.bindings) {
            if parameter.name != binding.name || parameter.ty.erase() != binding.ty {
                return Err(internal!("内部Answerのparameter署名が違う").into());
            }
            let key = format!("bind.{}", parameter.name);
            let selected = self
                .request
                .arguments
                .iter()
                .find(|argument| argument.name == key);
            match selected.map(|argument| &argument.value) {
                Some(Selector::Subject { snapshot, subject }) => {
                    if !matches!(self.graph.scalar(binding.value)?, Scalar::Subject {
                        snapshot: actual_snapshot, subject: actual_subject, ..
                    } if actual_snapshot == snapshot && actual_subject == subject)
                    {
                        return Err(internal!("内部Answerのsubject selectorが違う").into());
                    }
                }
                Some(selector @ Selector::Answer { .. }) => {
                    // Partial migration: shared $answer authentication remains cold.
                    self.environment.answer_binding_matches(
                        self.graph,
                        selector,
                        binding.value,
                        parameter.span,
                    )?;
                }
                _ => return Ok(false), // object/native binding keeps its full validator
            }
        }
        self.graph
            .validate_answer(answer, self.request.kind == QuestionKind::Check)?;
        if self.request.kind == QuestionKind::Check {
            let claim = answer.claim.ok_or(internal!("内部checkのclaimがない"))?;
            let Some(Payload::Proposition { instance }) = &self.graph.get(claim)?.payload else {
                return Err(internal!("内部checkのclaimが命題でない").into());
            };
            let Some(Payload::LawInstance {
                name: actual,
                bindings,
                ..
            }) = &self.graph.get(*instance)?.payload
            else {
                return Err(internal!("内部checkのLawInstanceがない").into());
            };
            if actual != name
                || bindings != &self.bindings
                || self.graph.get(*instance)?.arguments.first() != Some(&root.evaluation)
                || self.graph.get(claim)?.arguments != [*instance, root.evaluation]
            {
                return Err(internal!("内部checkのclaim/instance/root対応が違う").into());
            }
        }
        #[cfg(test)]
        data::observe_actual(
            self.declaration.span,
            self.graph.active,
            "internal_answer_finish",
            root.evaluation.0,
        );
        Ok(true)
    }
    fn finish_answer(&self, answer: &Answer) -> Result<(), Failure> {
        if !self.finish_internal_answer(answer)? {
            #[cfg(test)]
            data::observe_actual(
                self.declaration.span,
                self.graph.active,
                "answer_raw_fallback",
                0,
            );
            self.environment
                .validate_answer(self.graph, self.request, answer)?;
        }
        Ok(())
    }
    fn answer(
        &mut self,
        params: &[Param],
        guard: Option<ExprId>,
        body: ExprId,
        role: Option<Role>,
    ) -> Result<Answer, Failure> {
        if self.graph.active.instance.is_none() {
            self.bind(params)?;
        }
        if self.graph.active.instance.is_some()
            && let Some(plan) =
                self.environment
                    .universal_family_plan(self.graph, self.request, &self.bindings)?
        {
            return self.universal_law_answer(plan, role);
        }
        if self.request.kind == QuestionKind::Check
            && (guard.is_none() || self.graph.active.instance.is_none())
            && matches!(
                self.environment.indexes.inputs.law().exprs()[body].kind,
                ExprKind::Quant { .. }
            )
            && let Some(plan) =
                self.environment
                    .universal_quantifier_plan(self.graph, body, &self.bindings)?
        {
            return self.universal_law_answer(plan, role);
        }
        self.answer_regular(params, guard, body, role)
    }

    #[inline(never)]
    fn answer_regular(
        &mut self,
        params: &[Param],
        guard: Option<ExprId>,
        body: ExprId,
        role: Option<Role>,
    ) -> Result<Answer, Failure> {
        let guard_id = guard;
        let body_id = body;
        let guard = guard.map(|g| self.eval(g)).transpose()?;
        if (self.graph.active.instance.is_some() || self.graph.active.case.is_some())
            && guard
                .as_ref()
                .map(|g| self.graph.boolean(g.value()))
                .transpose()?
                .flatten()
                == Some(false)
        {
            return self.inapplicable_family_row(
                params,
                guard_id.expect("guard"),
                body_id,
                role,
                guard.as_ref().expect("guard"),
            );
        }
        let body = self.eval(body)?;
        let mut scope = body.scope.clone();
        if let Some(g) = &guard {
            scope.merge(&g.scope);
        }
        let support = Support::sum(
            vec![],
            std::iter::once(body.support.clone()).chain(guard.iter().map(|g| g.support.clone())),
        );
        let mut reasons = body.reasons.clone();
        if let Some(g) = &guard {
            reasons.extend(g.reasons.iter().cloned());
        }
        sort_reasons(&mut reasons);
        let mut answer = Answer {
            id: self.request.id.clone(),
            status: Decision::Undetermined,
            outputs: BTreeMap::from([("evaluation".into(), body.evaluation)]),
            claim: None,
            evidence: vec![],
            reasons: reasons.clone(),
            scope: scope.clone(),
        };
        if self.request.kind == QuestionKind::Evaluate {
            if let Some(value) = body.value() {
                answer.outputs.insert("value".into(), value);
                answer.status = Decision::Established;
            }
            return Ok(answer);
        }
        let instance = self.push(Node {
            ty: NodeType::LawInstance,
            payload: Some(Payload::LawInstance {
                name: self.declaration.name.clone(),
                role: match role.ok_or_else(|| Failure::Internal(internal!("Law role がない")))?
                {
                    Role::Required => "required",
                    Role::Optional => "optional",
                },
                bindings: self.bindings.clone(),
                guard: guard.as_ref().map(|g| g.expression),
                body: body.expression,
                occurrence: Location::Law {
                    span: self.declaration.span,
                },
            }),
            rule: Rule::Construction("law_instance"),
            arguments: std::iter::once(body.evaluation)
                .chain(guard.as_ref().map(|g| g.evaluation))
                .chain(self.bindings.iter().map(|b| b.value))
                .collect(),
            support: support.clone(),
            evidence: vec![],
            judgment: None,
            scope: scope.clone(),
            reasons: vec![],
        })?;
        // raw body の値と、guard による条件付き Law の値を区別する。
        let guard_value = guard
            .as_ref()
            .map(|g| self.graph.boolean(g.value()))
            .transpose()?;
        let conditional = guard_value.is_some_and(|g| g != Some(true));
        let (law_expression, law_value) = if conditional {
            self.tick(Checkpoint::Expression)?;
            let g = guard.as_ref().expect("明示 guard");
            let expression = self.conditional_expression(g, &body)?;
            let value = conditional_bool(guard_value.flatten(), self.graph.boolean(body.value())?)
                .map(|value| {
                    self.value(
                        Scalar::Bool(value),
                        Rule::Construction("evaluation"),
                        vec![instance, expression],
                        support.clone(),
                        scope.clone(),
                    )
                })
                .transpose()?;
            self.tick(Checkpoint::Expression)?;
            (expression, value)
        } else {
            (body.expression, body.value())
        };
        let applicability = match guard_value {
            None | Some(Some(true)) => "applicable",
            Some(Some(false)) => "not_applicable",
            Some(None) => "undetermined",
        };
        // 明示 guard の適用評価。parts は値を上書きせず元 guard/body を保持する。
        let evaluation = if let Some(g) = &guard {
            self.push_law_evaluation(Node {
                ty: NodeType::Evaluation(Type::Bool),
                payload: Some(Payload::Evaluation {
                    environment: self.environment.state.architecture_ref(),
                    expression: law_expression,
                    bindings: self.bindings.clone(),
                    parts: vec![
                        Part {
                            location: Location::Law {
                                span: self.environment.indexes.inputs.law().exprs()
                                    [guard_id.expect("明示 guard")]
                                .span,
                            },
                            value: g.value(),
                            residual: g.residual,
                            children: vec![g.evaluation],
                        },
                        Part {
                            location: Location::Law {
                                span: self.environment.indexes.inputs.law().exprs()[body_id].span,
                            },
                            value: body.value(),
                            residual: body.residual,
                            children: vec![body.evaluation],
                        },
                    ],
                    value: law_value,
                    applicability,
                }),
                rule: Rule::Construction("evaluation"),
                arguments: vec![instance, body.evaluation, g.evaluation],
                support: support.clone(),
                evidence: vec![],
                judgment: None,
                scope: scope.clone(),
                reasons: reasons.clone(),
            })?
        } else {
            body.evaluation
        };
        answer.outputs.insert("evaluation".into(), evaluation);
        self.answer_evaluation = Some(evaluation);
        let decision = match law_value.map(|r| self.graph.scalar(r)).transpose()? {
            Some(Scalar::Bool(true)) => Decision::Established,
            Some(Scalar::Bool(false)) => Decision::Refuted,
            None => Decision::Undetermined,
            _ => return Err(Failure::Internal(internal!("Law body が Bool でない"))),
        };
        let mut evidence = Vec::new();
        if let Some(value) = law_value {
            let (left, right) = match body.comparison.filter(|_| !conditional) {
                Some(pair) => pair,
                None => (
                    value,
                    self.value(
                        Scalar::Bool(true),
                        Rule::Construction("proposition"),
                        vec![instance],
                        vec![],
                        scope.clone(),
                    )?,
                ),
            };
            let e = self.push(Node {
                ty: NodeType::Evidence,
                payload: Some(Payload::EvaluationEvidence {
                    instance,
                    lhs: left,
                    rhs: right,
                    residual: if conditional || body.comparison.is_none() {
                        None
                    } else {
                        body.residual
                    },
                }),
                rule: Rule::Construction("evidence"),
                arguments: vec![instance, evaluation],
                support: support.clone(),
                evidence: vec![],
                judgment: None,
                scope: scope.clone(),
                reasons: vec![],
            })?;
            evidence.push(e);
            if decision == Decision::Refuted {
                for index in 0..self.graph.nodes.len() {
                    self.tick(Checkpoint::FiniteIteration)?;
                    let reference = NodeRef(index);
                    if matches!(
                        &self.graph.nodes[index].payload,
                        Some(Payload::Counterexample { .. })
                    ) && self
                        .graph
                        .evaluation_evidence_contains(evaluation, reference)?
                    {
                        evidence.push(reference);
                    }
                }
                let e = self.push(Node {
                    ty: NodeType::Evidence,
                    payload: Some(Payload::Counterexample {
                        bindings: self.bindings.clone(),
                        left,
                        right,
                        facts: support.materialize(self.control)?,
                    }),
                    rule: Rule::Construction("evidence"),
                    arguments: vec![instance, evaluation],
                    support: support.clone(),
                    evidence: vec![],
                    judgment: None,
                    scope: scope.clone(),
                    reasons: vec![],
                })?;
                evidence.push(e);
            }
        }
        let proposition = self.push(Node {
            ty: NodeType::Proposition,
            payload: Some(Payload::Proposition { instance }),
            rule: Rule::Construction("proposition"),
            arguments: vec![instance, evaluation],
            support,
            evidence: evidence.clone(),
            judgment: Some(Judgment {
                status: decision,
                evidence: evidence.clone(),
                reasons: reasons.clone(),
            }),
            scope,
            reasons,
        })?;
        answer.outputs.insert("proposition".into(), proposition);
        answer.claim = Some(proposition);
        answer.status = decision;
        answer.evidence = evidence;
        Ok(answer)
    }
}

pub fn evaluate_observed(
    prepared: PreparedObserved,
    control: &Control,
) -> Result<ObservedEvaluation, EvaluationFailure> {
    evaluate_observed_with_validator(prepared, control, |_, _, _, _| Ok(()))
}

/// Additional audit/failure hook, after intrinsic Answer completion.
/// The hook cannot replace either internal completion or raw fallback validation.
fn evaluate_observed_with_validator(
    prepared: PreparedObserved,
    control: &Control,
    after_answer: impl FnMut(
        &Environment<'_>,
        &Graph,
        &Request,
        &Answer,
    ) -> Result<(), ValidationFailure>,
) -> Result<ObservedEvaluation, EvaluationFailure> {
    evaluate_observed_with_reuse(prepared, control, None, after_answer)
}

/// 現在の検査済み三入力で再評価し、不変な有限修復関係・整数分解を前回と共有する。
pub fn reevaluate_observed(
    previous: &ObservedEvaluation,
    prepared: PreparedObserved,
    control: &Control,
) -> Result<ObservedEvaluation, EvaluationFailure> {
    evaluate_observed_with_reuse(prepared, control, Some(previous), |_, _, _, _| Ok(()))
}

/// 現在の三入力と要求を通常検査してからnativeな前回結果と再評価する。
pub fn reevaluate_observed_bytes(
    previous: &ObservedEvaluation,
    sources: archsig_input::input::InputSources,
    texts: &[&str],
    control: &Control,
) -> Result<ObservedEvaluation, EvaluationFailure> {
    let prepared =
        super::prepare_observed(sources, texts, control).map_err(EvaluationFailure::Prepare)?;
    reevaluate_observed(previous, prepared, control)
}

fn evaluate_observed_with_reuse(
    prepared: PreparedObserved,
    control: &Control,
    previous: Option<&ObservedEvaluation>,
    after_answer: impl FnMut(
        &Environment<'_>,
        &Graph,
        &Request,
        &Answer,
    ) -> Result<(), ValidationFailure>,
) -> Result<ObservedEvaluation, EvaluationFailure> {
    let Execution {
        graph,
        answers,
        issues,
        internal,
        not_implemented,
        repair_cache,
        integer_cache,
    } = execute_observed(&prepared, control, previous, None, after_answer);
    let answers: Vec<_> = answers
        .into_iter()
        .map(|a| a.expect("依存順は全要求を含む"))
        .collect();
    let status = run_status(
        control,
        internal,
        answers.iter().any(|a| a.status == Decision::Undetermined),
    );
    let evaluation = ObservedEvaluation {
        repair_cache,
        integer_cache,
        prepared,
        nodes: graph.nodes.into_vec(),
        #[cfg(test)]
        contexts: graph.contexts,
        #[cfg(test)]
        frames: graph.frames,
        #[cfg(test)]
        iterations: graph.iterations,
        #[cfg(test)]
        instances: graph.instances,
        #[cfg(test)]
        cases: graph.cases,
        #[cfg(test)]
        universal_witnesses: graph.universal_witnesses,
        answers,
        issues,
        status,
    };
    if let Some((declaration, location, feature)) = not_implemented {
        Err(EvaluationFailure::NotImplemented {
            declaration,
            location,
            feature,
            partial: Box::new(evaluation),
        })
    } else {
        Ok(evaluation)
    }
}

fn run_status(control: &Control, internal: bool, partial: bool) -> &'static str {
    if control.stop_reason().is_some() {
        "interrupted"
    } else if internal {
        "error"
    } else if partial {
        "partial"
    } else {
        "complete"
    }
}

struct Execution {
    graph: Graph,
    answers: Vec<Option<Answer>>,
    issues: Vec<Reason>,
    internal: bool,
    not_implemented: Option<(String, Location, String)>,
    repair_cache: Vec<std::sync::Arc<super::environment::repair_problem::reuse::Frame>>,
    integer_cache: Vec<std::sync::Arc<super::integer_fiber::reuse::Entry>>,
}

fn execute_observed(
    prepared: &PreparedObserved,
    control: &Control,
    previous: Option<&ObservedEvaluation>,
    mut delivery: Option<&mut delivery::DeliveryState<'_>>,
    mut after_answer: impl FnMut(
        &Environment<'_>,
        &Graph,
        &Request,
        &Answer,
    ) -> Result<(), ValidationFailure>,
) -> Execution {
    let mut graph = Graph::new(control);
    graph.requests = prepared.requests().requests().to_vec().into();
    let mut answers: Vec<Option<Answer>> = vec![None; prepared.requests().requests().len()];
    let mut issues = Vec::new();
    let mut internal = false;
    let sizes = |graph: &Graph| {
        (
            graph.nodes.len(),
            graph.frames.len(),
            graph.iterations.len(),
            graph.instances.len(),
            graph.cases.len(),
            graph.universal_witnesses.len(),
        )
    };
    let mut verified_prefix = (0, 0, 0, 0, 0, 0);
    let mut not_implemented = None;
    let mut repair_cache = vec![];
    let mut integer_cache = vec![];
    {
        let environment = Environment::with_prepared(prepared, control).ok();
        if let (Some(environment), Some(previous)) = (&environment, previous) {
            let current = prepared.inputs().sources();
            let old = previous.prepared.inputs().sources();
            if matches!(previous.status(), "complete" | "partial")
                && prepared.object.is_none()
                && previous.prepared.object.is_none()
                && current.definitions() == old.definitions()
                && current.law() == old.law()
            {
                environment.results.repair_relations.borrow_mut().previous =
                    previous.repair_cache.clone();
                environment.results.integer_factors.borrow_mut().previous =
                    previous.integer_cache.clone();
            }
        }
        for &index in prepared.requests().evaluation_order() {
            let request = &prepared.requests().requests()[index];
            let declaration = request
                .declaration()
                .map(|name| &prepared.inputs().law().declarations()[name]);
            let mut base = Scope::default();
            if let Some(declaration) = declaration {
                base.readings.insert(declaration.reading.clone());
            }
            let stop = control.stop_reason();
            if let Some(reason) = stop {
                let reason = Reason::stopped(&request.id, reason);
                issues.push(reason.clone());
                answers[index] = Some(Answer {
                    id: request.id.clone(),
                    status: Decision::Undetermined,
                    outputs: BTreeMap::new(),
                    claim: None,
                    evidence: vec![],
                    reasons: vec![reason],
                    scope: base,
                });
                continue;
            }
            // 公開する内部障害は失敗した処理名で示し、照合のdebug表現を出力へ渡さない。
            if internal {
                let reason =
                    Reason::internal(&request.id, "previous derivation verification".into());
                issues.push(reason.clone());
                answers[index] = Some(Answer {
                    id: request.id.clone(),
                    status: Decision::Undetermined,
                    outputs: BTreeMap::new(),
                    claim: None,
                    evidence: vec![],
                    reasons: vec![reason],
                    scope: base,
                });
                continue;
            }
            let environment = environment.as_ref().expect("停止しない環境構築は完成する");
            graph.active = super::call::Context {
                request: index,
                frame: None,
                iteration: None,
                instance: None,
                case: None,
            };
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
                let evaluate = if super::request::shared_repair_request(request) {
                    super::repair_problem::evaluate
                } else if request.kind == QuestionKind::AssembleMap {
                    super::model_map_result::evaluate
                } else if matches!(request.kind, QuestionKind::Build | QuestionKind::Assemble) {
                    super::build_result::evaluate
                } else if matches!(request.kind, QuestionKind::Solve | QuestionKind::Repair) {
                    super::change_result::evaluate
                } else if matches!(
                    request.kind,
                    QuestionKind::Localize | QuestionKind::Diagnose
                ) {
                    super::local_result::evaluate
                } else if request.kind == QuestionKind::Quotient {
                    super::quotient_result::evaluate
                } else if request.kind == QuestionKind::Compose {
                    super::public_compose::evaluate
                } else if request.kind == QuestionKind::Compare {
                    super::public_compare::evaluate
                } else {
                    super::public_map::evaluate
                };
                match evaluate(prepared, environment, &mut graph, request, control) {
                    Ok(answer) => {
                        let validated = control.stop_reason().is_none();
                        if validated {
                            if let Err(failure) = environment
                                .validate_answer(&graph, request, &answer)
                                .and_then(|()| after_answer(environment, &graph, request, &answer))
                            {
                                let reason = match failure {
                                    ValidationFailure::Stop(stop) => {
                                        Reason::stopped(&request.id, stop)
                                    }
                                    _other => {
                                        internal = true;
                                        Reason::internal(
                                            &request.id,
                                            format!("{} answer verification", request.kind.wire()),
                                        )
                                    }
                                };
                                issues.push(reason.clone());
                                if internal {
                                    answers[index] = Some(Answer {
                                        id: request.id.clone(),
                                        status: Decision::Undetermined,
                                        outputs: BTreeMap::new(),
                                        claim: None,
                                        evidence: vec![],
                                        reasons: vec![reason],
                                        scope: base,
                                    });
                                } else {
                                    let mut answer = answer;
                                    answer.reasons.push(reason);
                                    answers[index] = Some(answer);
                                }
                                continue;
                            }
                        }
                        issues.extend(answer.reasons.iter().cloned());
                        if let Some(stop) = control.stop_reason() {
                            issues.push(Reason::stopped(&request.id, stop));
                        }
                        graph.record_answer(index, answer.clone());
                        if validated {
                            environment
                                .keep_published_local_source(&graph, index, request, &answer);
                        }
                        verified_prefix = sizes(&graph);
                        answers[index] = Some(answer);
                    }
                    Err(failure) => {
                        let reason = match failure {
                            ValidationFailure::Stop(stop) => Reason::stopped(&request.id, stop),
                            ValidationFailure::UnsupportedExpression { location, feature }
                                if matches!(
                                    request.kind,
                                    QuestionKind::Solve
                                        | QuestionKind::Repair
                                        | QuestionKind::Quotient
                                        | QuestionKind::Localize
                                        | QuestionKind::Diagnose
                                ) =>
                            {
                                not_implemented = Some((
                                    request
                                        .declaration()
                                        .unwrap_or(request.kind.wire())
                                        .to_owned(),
                                    location,
                                    feature.clone(),
                                ));
                                internal = true;
                                Reason::internal(
                                    &request.id,
                                    format!("{} evaluation (not implemented)", request.kind.wire()),
                                )
                            }
                            _other => {
                                internal = true;
                                Reason::internal(
                                    &request.id,
                                    format!("{} construction", request.kind.wire()),
                                )
                            }
                        };
                        issues.push(reason.clone());
                        answers[index] = Some(Answer {
                            id: request.id.clone(),
                            status: Decision::Undetermined,
                            outputs: BTreeMap::new(),
                            claim: None,
                            evidence: vec![],
                            reasons: vec![reason],
                            scope: base,
                        });
                    }
                }
                continue;
            }
            if request.kind == QuestionKind::Needed {
                match super::needed::evaluate(&mut graph, environment, request, control) {
                    Ok((answer, stopped)) => {
                        graph.record_answer(index, answer.clone());
                        verified_prefix = sizes(&graph);
                        answers[index] = Some(answer);
                        if let Some(reason) = stopped {
                            issues.push(Reason::stopped(&request.id, reason));
                        }
                    }
                    Err(failure) => {
                        let reason = match failure {
                            ValidationFailure::Stop(reason) => Reason::stopped(&request.id, reason),
                            _other => {
                                internal = true;
                                Reason::internal(
                                    &request.id,
                                    "observation plan verification".into(),
                                )
                            }
                        };
                        issues.push(reason.clone());
                        answers[index] = Some(Answer {
                            id: request.id.clone(),
                            status: Decision::Undetermined,
                            outputs: BTreeMap::new(),
                            claim: None,
                            evidence: vec![],
                            reasons: vec![reason],
                            scope: base,
                        });
                    }
                }
                continue;
            }
            let declaration = declaration.expect("宣言を読む問い");
            let (_architecture, architecture_failure) = match environment.enter_architecture(&graph)
            {
                Ok(guard) => (Some(guard), None),
                Err(failure) => (None, Some(failure)),
            };
            let mut base = base;
            environment.state.merge_architecture_scope(&mut base);
            let mut evaluator = Evaluator {
                environment,
                graph: &mut graph,
                control,
                request,
                declaration,
                bindings: vec![],
                lexical: BTreeMap::new(),
                formal: BTreeMap::new(),
                base: base.clone(),
                retained_scope: Scope::default(),
                reasons: vec![],
                completed: BTreeMap::new(),
                answer_evaluation: None,
                verified_observed: None,
                completing: false,
                finite_universal: None,
                sources: BTreeMap::new(),
            };
            let (params, guard, body, role) = match &declaration.signature {
                Signature::View { params, body, .. } => (params, None, *body, None),
                Signature::Law {
                    params,
                    guard,
                    body,
                    role,
                } => (params, *guard, *body, Some(*role)),
                _ => unreachable!("要求解決済みの view/Law"),
            };
            if let Some(delivery) = delivery.as_deref_mut()
                && delivery.admitted[index]
            {
                let prefix = evaluator.graph.suffix_checkpoint();
                let mut progress = delivery::RootProgress::default();
                let result = (|| {
                    // Closed roots have no request dependencies. Their body
                    // rollback tracks only work from this root.
                    environment.discard_root_validation()?;
                    if let Some(failure) = architecture_failure {
                        return Err(failure.into());
                    }
                    evaluator.tick(Checkpoint::FiniteIteration)?;
                    evaluator.projection_conditions()?;
                    evaluator.bind(params)?;
                    if !evaluator.closed_root_eligible(body, guard)? || evaluator.is_family(params)
                    {
                        return Err(internal!("配送条件と実際の量化域が一致しない").into());
                    }
                    let answer = evaluator.closed_root_answer(params, body, &mut progress)?;
                    (delivery.after_root)(request).map_err(Failure::Internal)?;
                    let had_nodes = evaluator.graph.nodes.len() > prefix.node_len();
                    evaluator.graph.discard_root_suffix(&prefix)?;
                    environment.discard_root_validation()?;
                    Ok((answer, had_nodes))
                })();
                match result {
                    Ok((answer, had_nodes)) => {
                        delivery.has_nodes |= had_nodes;
                        delivery.answers[index] = Some(answer);
                        #[cfg(test)]
                        data::observe_actual(
                            declaration.span,
                            evaluator.graph.active,
                            "delivery_answer_committed",
                            index,
                        );
                        if let Err(Failure::Stop(signal)) =
                            evaluator.tick(Checkpoint::FiniteIteration)
                        {
                            issues.push(Reason::stopped(&request.id, signal));
                        }
                    }
                    Err(failure) => {
                        let reason = match failure {
                            Failure::Stop(signal) => {
                                delivery.tail = Some(delivery::RecordedTail {
                                    request_index: index,
                                    retained: progress.into_retained(),
                                });
                                Reason::stopped(&request.id, signal)
                            }
                            Failure::NotImplemented { location, feature } => {
                                not_implemented =
                                    Some((declaration.name.clone(), location, feature));
                                internal = true;
                                Reason::internal(
                                    &request.id,
                                    format!("{} evaluation", request.kind.wire()),
                                )
                            }
                            Failure::Internal(_) => {
                                internal = true;
                                Reason::internal(
                                    &request.id,
                                    format!("{} evaluation", request.kind.wire()),
                                )
                            }
                        };
                        let mut reasons = std::mem::take(&mut evaluator.reasons);
                        reasons.push(reason);
                        sort_reasons(&mut reasons);
                        let mut scope = std::mem::take(&mut evaluator.base);
                        scope.merge(&evaluator.retained_scope);
                        issues.extend(reasons.iter().cloned());
                        answers[index] = Some(Answer {
                            id: request.id.clone(),
                            status: Decision::Undetermined,
                            outputs: BTreeMap::new(),
                            claim: None,
                            evidence: vec![],
                            reasons,
                            scope,
                        });
                    }
                }
                continue;
            }
            let result = (|| {
                if let Some(failure) = architecture_failure {
                    return Err(failure.into());
                }
                evaluator.tick(Checkpoint::FiniteIteration)?;
                evaluator.projection_conditions()?;
                if let Some(answer) = evaluator
                    .environment
                    .unavailable_binding_answer(evaluator.graph, request)?
                {
                    evaluator
                        .environment
                        .validate_answer(evaluator.graph, request, &answer)?;
                    evaluator.verified_observed = Some(answer.clone());
                    return Ok(answer);
                }
                if evaluator.is_family(params) {
                    evaluator.family_answer(params, guard, body, role)
                } else {
                    evaluator.answer(params, guard, body, role)
                }
            })();
            let result = if result.as_ref().is_ok_and(|answer| {
                answer
                    .reasons
                    .iter()
                    .any(|reason| matches!(reason.kind, ReasonKind::DependencyBlocked { .. }))
            }) {
                result
            } else {
                evaluator.complete_answer(result, params, guard, body, role)
            };
            // Answer の検査は意味導出の完了前に行い、post 停止で完成済み Answer を捨てない。
            let result = result.and_then(|a| {
                evaluator.finish_answer(&a)?;
                after_answer(evaluator.environment, evaluator.graph, request, &a)?;
                Ok(a)
            });
            let result = match result {
                Err(Failure::NotImplemented { location, feature }) => {
                    not_implemented = Some((declaration.name.clone(), location, feature.clone()));
                    Err(Failure::Internal(internal!(
                        "{} evaluation (not implemented)",
                        request.kind.wire()
                    )))
                }
                result => result,
            };
            match result {
                Ok(answer) => {
                    issues.extend(answer.reasons.iter().cloned());
                    evaluator.graph.record_answer(index, answer.clone());
                    verified_prefix = sizes(evaluator.graph);
                    answers[index] = Some(answer);
                    if let Err(reason) = evaluator.tick(Checkpoint::FiniteIteration) {
                        let Failure::Stop(reason) = reason else {
                            unreachable!()
                        };
                        issues.push(Reason::stopped(&request.id, reason));
                    }
                }
                Err(failure) => {
                    let stopped = matches!(&failure, Failure::Stop(_));
                    let reason = match failure {
                        Failure::Stop(reason) => Reason::stopped(&request.id, reason),
                        Failure::Internal(_operation) => {
                            internal = true;
                            Reason::internal(
                                &request.id,
                                format!("{} evaluation", request.kind.wire()),
                            )
                        }
                        _ => unreachable!(),
                    };
                    if stopped && let Some(mut answer) = evaluator.verified_observed.take() {
                        // 凍結したControlへ再入せず、既に検査済みのclaimとそのproducerを保持する。
                        answer.reasons.push(reason);
                        sort_reasons(&mut answer.reasons);
                        issues.extend(evaluator.reasons.iter().cloned());
                        issues.extend(answer.reasons.iter().cloned());
                        answers[index] = Some(answer);
                        continue;
                    }
                    let mut reasons = evaluator.reasons.clone();
                    reasons.push(reason);
                    sort_reasons(&mut reasons);
                    let mut outputs = BTreeMap::new();
                    let mut scope = evaluator.base.clone();
                    // root が未完成でも、保持済みの依存式・値の範囲と由来を残す。
                    scope.merge(&evaluator.retained_scope);
                    // 集約済みの適用評価も、後続の証拠構成が停止した際に保持する。
                    if let Some(evaluation) = evaluator.answer_evaluation {
                        outputs.insert("evaluation".into(), evaluation);
                    }
                    // 明示 guard の適用集約が未完成なら生 body を回答へ昇格しない。
                    if let Some(completed) = evaluator.completed.get(&body)
                        && !evaluator.is_family(params)
                        && !evaluator.completing
                        && (request.kind == QuestionKind::Evaluate || guard.is_none())
                    {
                        outputs.insert("evaluation".into(), completed.evaluation);
                        scope.merge(&completed.scope);
                        if request.kind == QuestionKind::Evaluate
                            && let Some(v) = completed.value()
                        {
                            outputs.insert("value".into(), v);
                        }
                    }
                    issues.extend(reasons.iter().cloned());
                    answers[index] = Some(Answer {
                        id: request.id.clone(),
                        status: Decision::Undetermined,
                        outputs,
                        claim: None,
                        evidence: vec![],
                        reasons,
                        scope,
                    });
                }
            }
        }
        if delivery.is_none()
            && !internal
            && not_implemented.is_none()
            && control.stop_reason().is_none()
            && let Some(environment) = &environment
        {
            repair_cache =
                std::mem::take(&mut environment.results.repair_relations.borrow_mut().current);
            integer_cache =
                std::mem::take(&mut environment.results.integer_factors.borrow_mut().current);
        }
    }
    if internal {
        // Only completed, validated answers qualify the graph prefix for delivery.
        let (nodes, frames, iterations, instances, cases, universal) = verified_prefix;
        graph.nodes.truncate(nodes);
        graph.contexts.truncate(nodes);
        graph.frames.truncate(frames);
        graph.iterations.truncate(iterations);
        graph.instances.truncate(instances);
        graph.cases.truncate(cases);
        graph.universal_witnesses.truncate(universal);
        let checked = graph
            .checked_answers
            .iter()
            .map(|(index, _)| *index)
            .collect::<std::collections::BTreeSet<_>>();
        for (index, answer) in answers.iter_mut().enumerate() {
            if checked.contains(&index) {
                continue;
            }
            let Some(answer) = answer.as_mut() else {
                continue;
            };
            answer.outputs.clear();
            answer.claim = None;
            answer.evidence.clear();
            answer.scope = Scope::default();
            answer.reasons.retain(|reason| {
                matches!(reason.kind, ReasonKind::Internal(_) | ReasonKind::Stop(_))
            });
            for reason in &mut answer.reasons {
                reason.dependencies.clear();
                reason.missing.clear();
            }
        }
        issues.retain(|reason| {
            matches!(reason.kind, ReasonKind::Internal(_) | ReasonKind::Stop(_))
                || checked
                    .iter()
                    .any(|i| prepared.requests().requests()[*i].id == reason.request)
        });
    }
    sort_reasons(&mut issues);
    Execution {
        graph,
        answers,
        issues,
        internal,
        not_implemented,
        repair_cache,
        integer_cache,
    }
}

#[cfg(any(test, feature = "test-support"))]
#[doc(hidden)]
pub fn evaluate_observed_with_rejected_answer(
    prepared: PreparedObserved,
    control: &Control,
    rejected: &str,
) -> Result<ObservedEvaluation, EvaluationFailure> {
    evaluate_observed_with_validator(prepared, control, |env, graph, request, answer| {
        env.validate_answer(graph, request, answer)?;
        if request.id == rejected {
            Err(ValidationFailure::Internal(internal!(
                "injected final answer validation failure"
            )))
        } else {
            Ok(())
        }
    })
}

#[cfg(test)]
mod recheck_tests {
    use super::*;
    mod public_compare_tests {
        include!("public_compare_tests.rs");
    }
    mod public_path_compose_tests {
        include!("public_path_compose_tests.rs");
    }
    mod public_compose_tests {
        include!("public_compose_tests.rs");
    }
    mod public_map_tests {
        include!("public_map_tests.rs");
    }
    mod infinite_domain_tests {
        include!("infinite_domain_tests.rs");
    }
    mod infinite_quantifier_tests {
        include!("infinite_quantifier_tests.rs");
    }
    mod affine_field_chain_tests {
        include!("affine_field_chain_tests.rs");
    }
    mod affine_finite_tests {
        include!("affine_finite_tests.rs");
    }
    mod affine_finite_context_tests {
        include!("affine_finite_context_tests.rs");
    }
    use archsig_common::canonical::Json;
    mod reference_completion_tests {
        include!("reference_completion_tests.rs");
    }
    mod owner_family_completion_tests {
        include!("owner_family_completion_tests.rs");
    }
    mod finite_reference_field_tests {
        include!("finite_reference_field_tests.rs");
    }
    mod map_field_completion_tests {
        include!("map_field_completion_tests.rs");
    }
    mod identity_path_tests {
        include!("identity_path_tests.rs");
    }
    mod internal_path_tests {
        include!("internal_path_tests.rs");
    }
    mod correspondence_path_tests {
        include!("correspondence_path_tests.rs");
    }
    mod composed_path_tests {
        include!("composed_path_tests.rs");
    }
    mod owned_universal_call_tests {
        include!("owned_universal_call_tests.rs");
    }
    mod dependent_owner_completion_tests {
        include!("dependent_owner_completion_tests.rs");
    }
    mod mixed_owner_answer_binding_tests {
        include!("mixed_owner_answer_binding_tests.rs");
    }
    mod free_compound_answer_binding_tests {
        include!("free_compound_answer_binding_tests.rs");
    }
    mod free_owner_answer_binding_tests {
        include!("free_owner_answer_binding_tests.rs");
    }
    mod compound_owned_binding_tests {
        include!("compound_owned_binding_tests.rs");
    }
    mod owned_binding_tests {
        include!("owned_binding_tests.rs");
    }
    mod answer_dependent_family_tests {
        include!("answer_dependent_family_tests.rs");
    }
    mod answer_family_condition_tests {
        include!("answer_family_condition_tests.rs");
    }
    mod answer_projection_condition_tests {
        include!("answer_projection_condition_tests.rs");
    }
    mod answer_projection_tests {
        include!("answer_projection_tests.rs");
    }
    mod path_answer_projection_tests {
        include!("path_answer_projection_tests.rs");
    }
    mod answer_dependency_tests {
        include!("answer_dependency_tests.rs");
    }
    mod answer_binding_tests {
        include!("answer_binding_tests.rs");
    }
    include!("universal_tests.rs");
    include!("reservations_tests.rs");
    include!("dependent_family_tests.rs");
    include!("owned_family_tests.rs");
    include!("owned_type_tests.rs");
    include!("recursive_tree_tests.rs");
    include!("known_map_tests.rs");
    include!("finite_map_tests.rs");
    include!("owned_compound_tests.rs");
    include!("map_application_tests.rs");
    include!("engine_tests.rs");
    include!("term_tests.rs");
    include!("term_equality_tests.rs");
    include!("affine_term_tests.rs");
    include!("ordinary_tests.rs");
    include!("internal_answer_tests.rs");
    include!("ordinary_in_tests.rs");
    include!("owned_call_tests.rs");
    include!("owned_compound_call_tests.rs");
    include!("owned_partial_call_tests.rs");
    mod owned_map_tests {
        include!("owned_map_call_tests.rs");
    }
    mod unknown_map_domain_tests {
        include!("unknown_map_domain_tests.rs");
    }
    mod unknown_owned_type_tests {
        include!("unknown_owned_type_tests.rs");
    }
    mod partial_container_tests {
        include!("owned_partial_container_tests.rs");
    }
    fn affine_private_fixture(body: &str) -> InputSources {
        let definitions = r#"{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0","vocabularies":[{"semantics":"archsig/0.6.0","namespace":"Affine","version":"1","dependencies":[],"declarations":[{"kind":"entity","name":"Affine.Sample","meaning":"数値を観測する対象。","parameters":[],"fields":[{"name":"z","type":"Z","meaning":"整数。"},{"name":"k","type":"Z","meaning":"別整数。"},{"name":"q","type":"Q","meaning":"有理数。"},{"name":"p","type":"Bool","meaning":"条件。"}],"alignments":[]}]}]}"#;
        let checked = archsig_input::definition::check_definitions(&[(
            "definition0",
            definitions.as_bytes(),
        )])
        .unwrap();
        let digest = &checked.vocabularies()["Affine"].digest;
        let law = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Calc {{ use vocabulary Affine version "1" digest "{digest}";
{body}
}}"#
        );
        let map = format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[{{"namespace":"Affine","version":"1","digest":"{digest}"}}],"sources":[{{"id":"scan","uri":"urn:fixture:affine","revision":"r1","digest":"sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}}],"origins":[{{"id":"base","mode":"observed","method":"数値の対象を観測する。","locations":[{{"source":"scan","path":"sample.model","span":[0,1]}}]}}],"snapshots":[{{"id":"v","origin":"base","subjects":[{{"id":"sample","type":"Affine.Sample","origin":"base"}},{{"id":"other","type":"Affine.Sample","origin":"base"}}],"atoms":[]}},{{"id":"v2","origin":"base","subjects":[{{"id":"sample","type":"Affine.Sample","origin":"base"}}],"atoms":[]}}]}}"#
        );
        InputSources::from_bytes(
            vec![definitions.as_bytes().to_vec()],
            law.into_bytes(),
            map.into_bytes(),
        )
    }

    fn affine_private_example(body: &str, asks: &[&str]) -> ObservedEvaluation {
        let result = evaluate_observed_bytes(affine_private_fixture(body), asks, &quiet()).unwrap();
        assert_ne!(result.status(), "error", "{:?}", result.issues);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        result
    }

    #[test]
    fn public_projection_cancellation_keeps_first_signal_and_evaluation_unchanged() {
        use std::{cell::Cell, rc::Rc};
        let result = affine_private_example(
            "law required mixed(s:Sample):s.p and (s.z+1=s.z+2);",
            &["mixed=check(Calc.mixed,s=@v/sample)"],
        );
        let inspection = result.wire();
        let probes = Rc::new(Cell::new(0));
        let count = probes.clone();
        let measuring = Control::new(move |_| {
            count.set(count.get() + 1);
            None
        });
        let expected = result
            .result_wire_controlled(&measuring, Checkpoint::Expression)
            .unwrap();
        // 実際の表示処理の入口・途中・末尾で止め、固定probe回数へ依存しない。
        for signal in [Signal::Int, Signal::Term] {
            for stop in [1, probes.get() / 2, probes.get()] {
                let count = Cell::new(0);
                let control = Control::new(move |_| {
                    count.set(count.get() + 1);
                    (count.get() >= stop).then_some(signal)
                });
                assert_eq!(
                    result.result_wire_controlled(&control, Checkpoint::Expression),
                    Err(signal)
                );
                assert_eq!(control.stop_reason(), Some(signal));
                assert_eq!(
                    result.result_wire_controlled(&control, Checkpoint::Expression),
                    Err(signal)
                );
                assert_eq!(result.result_wire(), expected);
                assert_eq!(result.wire(), inspection);
            }
        }
    }

    // own Source, 実左右、差Expression、残差、正規化、比較Bool。
    fn affine_comparison_chain(result: &ObservedEvaluation, normalization: usize) -> [usize; 7] {
        let node = &result.nodes[normalization];
        let Some(Payload::Normalization {
            before,
            after,
            steps,
        }) = &node.payload
        else {
            unreachable!()
        };
        let own = node.arguments[0].0;
        let left = node.arguments[1].0;
        let right = node.arguments[2].0;
        assert_eq!(before.0, node.arguments[3].0);
        assert_eq!(after.0, node.arguments[4].0);
        assert_eq!(steps.len(), 3);
        let boolean = result
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                (index > normalization
                    && matches!(node.scalar_payload(), Some(Scalar::Bool(_)))
                    && node.evidence == [NodeRef(normalization)])
                .then_some(index)
            })
            .unwrap();
        [own, left, right, before.0, after.0, normalization, boolean]
    }

    fn affine_comparison_proofs(result: &ObservedEvaluation) -> Vec<usize> {
        result
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(index, node)| {
                matches!(&node.payload, Some(Payload::Normalization { .. })).then_some(index)
            })
            .collect()
    }

    #[test]
    fn affine_comparison_finite_case_and_law_evidence_retain_original_unknown_operands() {
        let result = affine_private_example(
            "law required mixed(s:Sample):s.p or (s.z+1=s.z+2);",
            &["mixed=check(Calc.mixed,s=@v/sample)"],
        );
        assert_eq!(result.status(), "partial");
        assert_eq!(result.answers[0].status, Decision::Undetermined);
        // The false affine comparison leaves the whole disjunction dependent
        // on the missing Bool, so both real completion contexts are necessary
        // for this cross-case producer-forgery test.
        let proofs = affine_comparison_proofs(&result);
        let cases = proofs
            .iter()
            .copied()
            .filter(|index| result.contexts[*index].case.is_some())
            .collect::<Vec<_>>();
        assert_eq!(cases.len(), 2);
        let prior = affine_comparison_chain(&result, cases[0]);
        let target = affine_comparison_chain(&result, cases[1]);
        assert_ne!(
            result.contexts[prior[5]].case,
            result.contexts[target[5]].case
        );
        assert_eq!(
            data_scalar_at(&result, prior[4]),
            data_scalar_at(&result, target[4])
        );
        completion_mutation(&result, target[3], |nodes| {
            nodes[target[3]].arguments[0] = NodeRef(prior[0])
        });
        completion_mutation(&result, target[5], |nodes| {
            nodes[target[5]].arguments[4] = NodeRef(prior[4])
        });
        let direct = affine_private_example(
            "law required no(s:Sample):s.z+1=s.z+2;",
            &["no=check(Calc.no,s=@v/sample)"],
        );
        let chain = affine_comparison_chain(&direct, affine_comparison_proofs(&direct)[0]);
        let evaluation_evidence = direct.answers[0]
            .evidence
            .iter()
            .find_map(|r| {
                matches!(
                    &direct.nodes[r.0].payload,
                    Some(Payload::EvaluationEvidence { .. })
                )
                .then_some(r.0)
            })
            .unwrap();
        let counterexample = direct.answers[0]
            .evidence
            .iter()
            .find_map(|r| {
                matches!(
                    &direct.nodes[r.0].payload,
                    Some(Payload::Counterexample { .. })
                )
                .then_some(r.0)
            })
            .unwrap();
        let Some(Payload::EvaluationEvidence {
            lhs,
            rhs,
            residual: Some(residual),
            ..
        }) = &direct.nodes[evaluation_evidence].payload
        else {
            unreachable!()
        };
        assert_eq!([lhs.0, rhs.0, residual.0], [chain[1], chain[2], chain[4]]);
        let Some(Payload::Counterexample { left, right, .. }) =
            &direct.nodes[counterexample].payload
        else {
            unreachable!()
        };
        assert_eq!([left.0, right.0], [chain[1], chain[2]]);
        for child in [*left, *right] {
            assert!(matches!(
                &direct.nodes[child.0].payload,
                Some(Payload::Evaluation { value: None, .. })
            ));
        }
        completion_mutation(&direct, evaluation_evidence, |nodes| {
            let Some(Payload::EvaluationEvidence { lhs, rhs, .. }) =
                &mut nodes[evaluation_evidence].payload
            else {
                unreachable!()
            };
            std::mem::swap(lhs, rhs);
        });
        completion_mutation(&direct, counterexample, |nodes| {
            let Some(Payload::Counterexample { left, right, .. }) =
                &mut nodes[counterexample].payload
            else {
                unreachable!()
            };
            std::mem::swap(left, right);
        });
        completion_mutation(&direct, counterexample, |nodes| {
            let Some(Payload::Counterexample { facts, .. }) = &mut nodes[counterexample].payload
            else {
                unreachable!()
            };
            facts.clear();
        });
    }

    #[test]
    fn affine_comparison_verified_answer_stop_retains_current_and_prior_results() {
        affine_comparison_phase_stop();
    }

    fn affine_comparison_phase_stop() {
        use archsig_input::result::Signal;
        use std::{cell::Cell, rc::Rc};
        let sources = affine_private_fixture(
            "view seed():Z=7; law required prior():1=2; view hole(s:Sample):Z=s.z; view current(s:Sample):Bool=s.q=s.q; view later():Z=19;",
        );
        let asks = [
            "seed=evaluate(Calc.seed)",
            "prior=check(Calc.prior)",
            "hole=evaluate(Calc.hole,s=@v/sample)",
            "current=evaluate(Calc.current,s=@v/sample)",
            "later=evaluate(Calc.later)",
        ];
        let normal = evaluate_observed_bytes(sources.clone(), &asks, &quiet()).unwrap();
        assert_eq!(normal.status(), "partial");
        assert_eq!(normal.answers[0].status, Decision::Established);
        assert_eq!(normal.answers[1].status, Decision::Refuted);
        assert!(!normal.answers[1].evidence.is_empty());
        assert_eq!(normal.answers[2].status, Decision::Undetermined);
        assert!(
            normal.answers[2]
                .reasons
                .iter()
                .any(|reason| matches!(reason.kind, ReasonKind::Missing))
        );
        assert_eq!(normal.answers[3].status, Decision::Established);
        assert_eq!(
            data_scalar_at(&normal, normal.answers[3].outputs["value"].0),
            &Scalar::Bool(true)
        );
        let chain = affine_comparison_chain(&normal, affine_comparison_proofs(&normal)[0]);
        for target in [chain[3], chain[4], chain[5], chain[6]] {
            rebuild_for_origin_and_support_recheck(&normal, &normal.nodes[..=target]).unwrap();
        }
        let expected = Signal::Term;
        let armed = Rc::new(Cell::new(false));
        let probes = Rc::new(Cell::new(0));
        let frozen = Rc::new(Cell::new(None));
        let (arm, count, freeze) = (armed.clone(), probes.clone(), frozen.clone());
        let control = Control::new(move |point| {
            count.set(count.get() + 1);
            if arm.replace(false) {
                assert_eq!(point, Checkpoint::FiniteIteration);
                assert!(freeze.replace(Some(count.get())).is_none());
                Some(Signal::Term)
            } else {
                None
            }
        });
        let prepared = prepare_observed(sources, &asks, &control).unwrap();
        let stopped = evaluate_observed_with_validator(
            prepared,
            &control,
            |environment, graph, request, answer| {
                environment.validate_answer(graph, request, answer)?;
                if request.id == "current" {
                    armed.set(true)
                }
                Ok(())
            },
        );
        let stopped = stopped.unwrap();
        assert_eq!(stopped.status(), "interrupted", "{:?}", stopped.issues);
        assert_eq!(control.stop_reason(), Some(expected));
        let Json::Obj(ref normal_wire) = normal.wire() else {
            unreachable!()
        };
        let Json::Obj(ref stopped_wire) = stopped.wire() else {
            unreachable!()
        };
        let (Json::Arr(normal_answers), Json::Arr(stopped_answers)) =
            (&normal_wire["answers"], &stopped_wire["answers"])
        else {
            unreachable!()
        };
        assert_eq!(&stopped_answers[..3], &normal_answers[..3]);
        assert_eq!(stopped_answers[3], normal_answers[3]);
        for answer in &stopped.answers[4..] {
            let reason = answer
                .reasons
                .iter()
                .find(|reason| matches!(&reason.kind,ReasonKind::Stop(actual) if actual==&expected))
                .unwrap();
            let Json::Obj(ref actual) = reason.wire() else {
                unreachable!()
            };
            let Json::Obj(ref expected) = expected.issue() else {
                unreachable!()
            };
            assert_eq!(actual["details"], expected["details"]);
        }
        assert!(stopped.answers[4].outputs.is_empty());
        assert!(!stopped.contexts.iter().any(|context| context.request == 4));
        assert!(!stopped.nodes.iter().enumerate().any(|(index, node)| {
            stopped.contexts[index].request == 3
                && matches!(
                    &node.payload,
                    Some(Payload::Counterexample { .. } | Payload::FiniteExhaustion { .. })
                )
        }));
        let (Json::Arr(normal_nodes), Json::Arr(stopped_nodes)) =
            (&normal_wire["nodes"], &stopped_wire["nodes"])
        else {
            unreachable!()
        };
        assert_eq!(stopped_nodes, &normal_nodes[..stopped_nodes.len()]);
        rebuild_for_origin_and_support_recheck(&stopped, &stopped.nodes).unwrap();
        let before = probes.get();
        assert_eq!(probes.get(), before);
    }

    #[test]
    fn affine_constants_recheck_comparison_residual_counterexample_and_missing_origin() {
        let result = affine_private_example(
            "view hole(s:Sample):Z=s.z; law required yes(s:Sample):s.z-s.z=0; law required no(s:Sample):s.z-s.z=1;",
            &[
                "hole=evaluate(Calc.hole,s=@v/sample)",
                "yes=check(Calc.yes,s=@v/sample)",
                "no=check(Calc.no,s=@v/sample)",
            ],
        );
        assert_eq!(result.status(), "partial");
        assert_eq!(result.answers[0].status, Decision::Undetermined);
        assert!(!result.answers[0].outputs.contains_key("value"));
        assert_eq!(result.answers[1].status, Decision::Established);
        assert_eq!(result.answers[2].status, Decision::Refuted);
        for answer in &result.answers[1..] {
            assert!(
                answer
                    .reasons
                    .iter()
                    .any(|reason| matches!(reason.kind, ReasonKind::Missing))
            );
            assert!(!answer.evidence.is_empty());
            let scalar = result
                .nodes
                .iter()
                .enumerate()
                .find_map(|(index, node)| {
                    (result.contexts[index].request == if answer.id == "yes" { 1 } else { 2 }
                        && matches!(&node.rule, Rule::Input { kind: "law", .. })
                        && matches!(node.scalar_payload(), Some(Scalar::Bool(_))))
                    .then_some(index)
                })
                .unwrap();
            completion_mutation(&result, scalar, |nodes| {
                nodes[scalar].payload = Some(Payload::scalar(Scalar::Bool(answer.id != "yes")))
            });
        }
        let residual = result.nodes.iter().enumerate().find_map(|(index,node)| {
            (result.contexts[index].request == 2 && matches!(&node.rule, Rule::Construction("evaluation")) && matches!(node.scalar_payload(), Some(Scalar::Z(value)) if *value == (-1).into())).then_some(index)
        }).unwrap();
        completion_mutation(&result, residual, |nodes| {
            nodes[residual].payload = Some(Payload::scalar(Scalar::Z(0.into())))
        });
        let counterexample = result.answers[2]
            .evidence
            .iter()
            .find_map(|r| {
                matches!(
                    &result.nodes[r.0].payload,
                    Some(Payload::Counterexample { .. })
                )
                .then_some(r.0)
            })
            .unwrap();
        let Some(Payload::Counterexample {
            left, right, facts, ..
        }) = &result.nodes[counterexample].payload
        else {
            unreachable!()
        };
        assert_eq!(data_scalar_at(&result, left.0), &Scalar::Z(0.into()));
        assert_eq!(data_scalar_at(&result, right.0), &Scalar::Z(1.into()));
        assert_eq!(
            facts,
            &[Fact::from(archsig_input::archmap::FactData {
                snapshot: "v".into(),
                subject: "sample".into(),
                field: None,
                atom: None,
            })]
        );
        assert!(result.answers[2].reasons.iter().any(|reason| {
            matches!(reason.kind, ReasonKind::Missing)
                && reason
                    .missing
                    .contains(&Fact::from(archsig_input::archmap::FactData {
                        snapshot: "v".into(),
                        subject: "sample".into(),
                        field: Some("Affine.Sample.z".into()),
                        atom: None,
                    }))
        }));
        completion_mutation(&result, counterexample, |nodes| {
            let Some(Payload::Counterexample { facts, .. }) = &mut nodes[counterexample].payload
            else {
                unreachable!()
            };
            facts.clear();
        });
        completion_mutation(&result, counterexample, |nodes| {
            let Some(Payload::Counterexample { left, right, .. }) =
                &mut nodes[counterexample].payload
            else {
                unreachable!()
            };
            std::mem::swap(left, right);
        });
    }

    #[test]
    fn affine_verified_current_post_stop_retains_value_and_unstarted_request() {
        affine_private_phase_stop();
    }

    fn affine_private_phase_stop() {
        use archsig_input::result::Signal;
        use std::{cell::Cell, rc::Rc};
        let sources = affine_private_fixture(
            "view seed():Z=7; law required prior():1=2; view hole(s:Sample):Z=s.z; view current(s:Sample):Q=s.q-s.q; view later():Z=19;",
        );
        let asks = [
            "seed=evaluate(Calc.seed)",
            "prior=check(Calc.prior)",
            "hole=evaluate(Calc.hole,s=@v/sample)",
            "current=evaluate(Calc.current,s=@v/sample)",
            "later=evaluate(Calc.later)",
        ];
        let normal = evaluate_observed_bytes(sources.clone(), &asks, &quiet()).unwrap();
        assert_eq!(normal.status(), "partial");
        assert_eq!(normal.answers[0].status, Decision::Established);
        assert_eq!(normal.answers[1].status, Decision::Refuted);
        assert_eq!(normal.answers[2].status, Decision::Undetermined);
        assert_eq!(normal.answers[3].status, Decision::Established);
        assert_eq!(
            data_scalar_at(&normal, normal.answers[3].outputs["value"].0),
            &Scalar::Q(0.into(), 1.into())
        );
        assert!(!normal.answers[1].evidence.is_empty());
        assert!(
            normal.answers[2]
                .reasons
                .iter()
                .any(|reason| matches!(reason.kind, ReasonKind::Missing))
        );
        let expected = Signal::Term;
        let armed = Rc::new(Cell::new(false));
        let probes = Rc::new(Cell::new(0));
        let frozen = Rc::new(Cell::new(None));
        let (arm, count, freeze) = (armed.clone(), probes.clone(), frozen.clone());
        let control = Control::new(move |point| {
            count.set(count.get() + 1);
            if arm.replace(false) {
                assert_eq!(point, Checkpoint::FiniteIteration);
                assert!(freeze.replace(Some(count.get())).is_none());
                Some(Signal::Term)
            } else {
                None
            }
        });
        let prepared = prepare_observed(sources, &asks, &control).unwrap();
        let stopped = evaluate_observed_with_validator(
            prepared,
            &control,
            |environment, graph, request, answer| {
                environment.validate_answer(graph, request, answer)?;
                if request.id == "current" {
                    armed.set(true)
                }
                Ok(())
            },
        );
        let stopped = stopped.unwrap();
        assert_eq!(stopped.status(), "interrupted", "{:?}", stopped.issues);
        assert_eq!(control.stop_reason(), Some(expected));
        let Json::Obj(ref normal_wire) = normal.wire() else {
            unreachable!()
        };
        let Json::Obj(ref stopped_wire) = stopped.wire() else {
            unreachable!()
        };
        let (Json::Arr(normal_answers), Json::Arr(stopped_answers)) =
            (&normal_wire["answers"], &stopped_wire["answers"])
        else {
            unreachable!()
        };
        assert_eq!(&stopped_answers[..3], &normal_answers[..3]);
        assert_eq!(stopped_answers[3], normal_answers[3]);
        for answer in &stopped.answers[4..] {
            let reason = answer
                .reasons
                .iter()
                .find(|reason| matches!(&reason.kind,ReasonKind::Stop(actual) if actual==&expected))
                .unwrap();
            let Json::Obj(ref reason_wire) = reason.wire() else {
                unreachable!()
            };
            let Json::Obj(ref expected_wire) = expected.issue() else {
                unreachable!()
            };
            assert_eq!(reason_wire["details"], expected_wire["details"]);
        }
        assert_eq!(stopped.answers[4].status, Decision::Undetermined);
        assert!(stopped.answers[4].outputs.is_empty());
        assert!(!stopped.contexts.iter().any(|context| context.request == 4));
        assert!(!stopped.nodes.iter().enumerate().any(|(index, node)| {
            stopped.contexts[index].request == 3
                && matches!(
                    &node.payload,
                    Some(Payload::Counterexample { .. } | Payload::FiniteExhaustion { .. })
                )
        }));
        let (Json::Arr(normal_nodes), Json::Arr(stopped_nodes)) =
            (&normal_wire["nodes"], &stopped_wire["nodes"])
        else {
            unreachable!()
        };
        assert_eq!(stopped_nodes, &normal_nodes[..stopped_nodes.len()]);
        rebuild_for_origin_and_support_recheck(&stopped, &stopped.nodes).unwrap();
        let before = probes.get();
        assert_eq!(probes.get(), before);
    }

    #[test]
    fn answer_identity_failure_reaches_driver_and_preserves_prior_results() {
        fn prepare(control: &Control) -> PreparedObserved {
            let law = include_str!("../../../../tests/fixtures/counter.law").replace(
                "view amount(s: State): Z = s.count;",
                "view amount(s: State): Z = s.count;\n  view later(s: State): Z = s.count + 137;",
            );
            prepare_observed(
                InputSources::from_bytes(
                    vec![include_bytes!("../../../../tests/fixtures/counter.atoms.json").to_vec()],
                    law.into_bytes(),
                    include_str!("../../../../tests/fixtures/counter.archmap.json")
                        .replace("\"value\": \"2\"", "\"value\": \"12\"")
                        .into_bytes(),
                ),
                &[
                    "amount=evaluate(CountCheck.amount,s=@v/s)",
                    "bounded=check(CountAudit.bounded,s=@v/s)",
                    "fault=check(CountCheck.nonnegative,s=@v/s)",
                    "later=evaluate(CountCheck.later,s=@v/s)",
                ],
                control,
            )
            .unwrap()
        }

        let normal_control = Control::unlimited();
        let normal_prepared = prepare(&normal_control);
        let normal = evaluate_observed(normal_prepared, &normal_control).unwrap();
        assert_eq!(normal.status(), "complete");
        assert!(normal.issues.is_empty());
        assert_eq!(normal.answers[2].status, Decision::Established);
        assert!(normal.answers[2].claim.is_some());
        let mut normal_graph = Graph::default();
        normal_graph.nodes = normal.nodes.clone().into();
        assert_eq!(
            normal_graph
                .scalar(normal.answers[3].outputs["value"])
                .unwrap(),
            &Scalar::Z(149.into())
        );

        let control = Control::unlimited();
        let prepared = prepare(&control);
        let Signature::View { body: later, .. } =
            &prepared.inputs().law().declarations()["CountCheck.later"].signature
        else {
            unreachable!()
        };
        let later_span = prepared.inputs().law().exprs()[*later].span;
        let mut validated = Vec::new();
        let mut original_failure = None;
        let result = evaluate_observed_with_validator(
            prepared,
            &control,
            |environment, graph, request, answer| {
                validated.push(request.id.clone());
                environment.validate_answer(graph, request, answer)?;
                if request.id != "fault" {
                    return Ok(());
                }
                assert_eq!(answer.status, Decision::Established);
                assert!(answer.claim.is_some());
                assert!(!answer.evidence.is_empty());
                let mut wrong = answer.clone();
                wrong.id = "different-request".into();
                let failure = environment.validate_answer(graph, request, &wrong);
                let Err(ValidationFailure::Internal(operation)) = &failure else {
                    panic!("実validatorはAnswerの帰属不整合をInternalで拒否する")
                };
                original_failure = Some(operation.clone());
                failure
            },
        )
        .unwrap();
        assert_eq!(result.status(), "error");
        assert!(control.stop_reason().is_none());
        assert_eq!(validated, ["amount", "bounded", "fault"]);
        assert_eq!(
            original_failure.as_ref().map(|error| error.message()),
            Some("Answer ID が元Requestと違う")
        );
        assert_eq!(result.answers.len(), 4);
        let mut graph = Graph::default();
        graph.nodes = result.nodes.clone().into();
        let amount = &result.answers[0];
        assert_eq!(amount.status, Decision::Established);
        assert!(amount.claim.is_none());
        assert!(amount.evidence.is_empty());
        assert_eq!(
            graph.get(amount.outputs["value"]).unwrap().ty,
            NodeType::Value(Type::Z)
        );
        assert_eq!(
            graph.scalar(amount.outputs["value"]).unwrap(),
            &Scalar::Z(12.into())
        );
        let count = Fact::from(archsig_input::archmap::FactData {
            snapshot: "v".into(),
            subject: "s".into(),
            field: Some("Counter.State.count".into()),
            atom: Some("count".into()),
        });
        assert!(
            graph
                .get(amount.outputs["evaluation"])
                .unwrap()
                .support
                .materialize_for_test()
                .contains(&count)
        );
        let bounded = &result.answers[1];
        assert_eq!(bounded.status, Decision::Refuted);
        let claim = graph.get(bounded.claim.unwrap()).unwrap();
        assert_eq!(claim.ty, NodeType::Proposition);
        let judgment = claim.judgment.as_ref().unwrap();
        assert_eq!(judgment.status, Decision::Refuted);
        assert_eq!(judgment.evidence, bounded.evidence);
        assert!(claim.support.materialize_for_test().contains(&count));
        let counterexample = bounded
            .evidence
            .iter()
            .find_map(|r| {
                let node = graph.get(*r).unwrap();
                if let Some(Payload::Counterexample {
                    bindings,
                    left,
                    right,
                    facts,
                }) = &node.payload
                {
                    Some((node, bindings, left, right, facts))
                } else {
                    None
                }
            })
            .expect("先行Lawの元反例を保持する");
        let (node, bindings, left, right, facts) = counterexample;
        assert_eq!(graph.scalar(*left).unwrap(), &Scalar::Z(12.into()));
        assert_eq!(graph.scalar(*right).unwrap(), &Scalar::Z(10.into()));
        assert!(node.support.materialize_for_test().contains(&count));
        assert!(facts.contains(&count));
        assert_eq!(bindings[0].name, "s");
        assert_eq!(
            graph.scalar(bindings[0].value).unwrap(),
            &Scalar::Subject {
                snapshot: "v".into(),
                subject: "s".into(),
                entity: "Counter.State".into(),
            }
        );
        assert!(result.nodes.iter().any(|node| {
            node.support.materialize_for_test().contains(&count)
                && node.ty == NodeType::Value(Type::Z)
                && node.payload == Some(Payload::scalar(Scalar::Z(12.into())))
                && matches!(&node.rule,
                Rule::FieldValue { kind: "atom", location: Some(Location::ArchMap { pointer, .. }) }
                if pointer == "/snapshots/0/atoms/0/value")
                && matches!(node.arguments.as_slice(), [source, base]
                    if matches!(graph.get(*source).map(|n| &n.ty), Ok(NodeType::Expression(Type::Z)))
                    && matches!(graph.get(*base).map(|n| &n.payload),
                        Ok(Some(Payload::Evaluation { value: Some(owner), .. }))
                        if graph.scalar(*owner).is_ok_and(|value| matches!(value,
                            Scalar::Subject { snapshot, subject, entity }
                            if snapshot == "v" && subject == "s" && entity == "Counter.State"))))
        }));
        let Json::Obj(ref normal_wire) = normal.wire() else {
            unreachable!()
        };
        let Json::Obj(ref failed_wire) = result.wire() else {
            unreachable!()
        };
        let (Json::Arr(normal_answers), Json::Arr(failed_answers)) =
            (&normal_wire["answers"], &failed_wire["answers"])
        else {
            unreachable!()
        };
        assert_eq!(&failed_answers[..2], &normal_answers[..2]);
        let (Json::Arr(normal_nodes), Json::Arr(failed_nodes)) =
            (&normal_wire["nodes"], &failed_wire["nodes"])
        else {
            unreachable!()
        };
        assert_eq!(failed_nodes, &normal_nodes[..failed_nodes.len()]);
        for (index, operation) in [
            (2, "check evaluation"),
            (3, "previous derivation verification"),
        ] {
            let answer = &result.answers[index];
            assert_eq!(answer.status, Decision::Undetermined);
            assert!(answer.claim.is_none());
            assert!(answer.evidence.is_empty());
            assert!(!answer.outputs.contains_key("proposition"));
            assert_eq!(answer.reasons.len(), 1);
            let reason = &answer.reasons[0];
            assert!(matches!(&reason.kind, ReasonKind::Internal(value) if value == operation));
            let wire = reason.wire();
            let Json::Obj(wire) = &wire else {
                unreachable!()
            };
            let Json::Str(message) = &wire["message"] else {
                unreachable!()
            };
            assert!(message.is_ascii());
            assert!(message.contains(operation));
            assert_eq!(
                wire["details"],
                Json::obj([("operation", Json::str(operation))])
            );
            assert_eq!(reason.request, answer.id);
            assert!(reason.location.is_none());
            assert!(
                result
                    .issues
                    .iter()
                    .any(|issue| issue.wire() == reason.wire())
            );
        }
        assert_eq!(result.issues.len(), 2);
        // 検査で失敗した回答の出力は未検査の末尾として配送しない。
        assert!(result.answers[2].outputs.is_empty());
        assert!(result.answers[3].outputs.is_empty());
        assert!(result.nodes.iter().all(|node| !matches!(&node.rule,
            Rule::Input { location: Location::Law { span }, .. }
            if later_span.0 <= span.0 && span.1 <= later_span.1
        )));
        assert!(
            result
                .nodes
                .iter()
                .all(|node| !matches!(node.scalar_payload(),
                    Some(Scalar::Z(value)) if *value == 149.into()
                ))
        );
    }

    fn value_examples(missing: bool) -> ObservedEvaluation {
        let law = include_str!("../../../../tests/fixtures/counter.law").replace(
            "view amount(s: State): Z = s.count;",
            "view amount(s: State): Z = s.count;\n  view zero(s: State): Z = 0;\n  view yes(s: State): Bool = true;\n  view no(s: State): Bool = false;\n  view negative(s: State): Z = -s.count;\n  view same(s: State): Bool = s.count = 10;\n  view sameBool(s: State): Bool = true = false;",
        );
        let mut map = include_str!("../../../../tests/fixtures/counter.archmap.json").to_owned();
        if missing {
            map = map.replace(
                r#"{"id": "count", "subject": "s", "field": "Counter.State.count", "value": "2", "origin": "model"}"#,
                "",
            );
        }
        evaluate_observed_bytes(
            InputSources::from_bytes(
                vec![include_bytes!("../../../../tests/fixtures/counter.atoms.json").to_vec()],
                law.into_bytes(),
                map.into_bytes(),
            ),
            &[
                "amount=evaluate(CountCheck.amount,s=@v/s)",
                "zero=evaluate(CountCheck.zero,s=@v/s)",
                "yes=evaluate(CountCheck.yes,s=@v/s)",
                "no=evaluate(CountCheck.no,s=@v/s)",
                "negative=evaluate(CountCheck.negative,s=@v/s)",
                "judgment=check(CountCheck.nonnegative,s=@v/s)",
                "same=evaluate(CountCheck.same,s=@v/s)",
                "sameBool=evaluate(CountCheck.sameBool,s=@v/s)",
            ],
            &Control::unlimited(),
        )
        .unwrap()
    }
    #[test]
    fn rejects_literal_evaluation_value_substitution_and_omission() {
        let result = value_examples(false);
        assert_eq!(result.status(), "complete");
        for (answer, replacement) in [(1, 0), (3, 2)] {
            let evaluation = result.answers[answer].outputs["evaluation"];
            let replacement = result.answers[replacement].outputs["value"];
            assert!(replacement.0 < evaluation.0, "差替え先は既出の正しい値");
            for new_value in [Some(replacement), None] {
                recheck_mutation(&result, |nodes| {
                    let Some(Payload::Evaluation { value, parts, .. }) =
                        &mut nodes[evaluation.0].payload
                    else {
                        unreachable!()
                    };
                    *value = new_value;
                    parts[0].value = new_value;
                });
            }
        }
    }
    #[test]
    fn rejects_negation_result_omission_and_wrong_value() {
        for missing in [false, true] {
            let result = value_examples(missing);
            assert_eq!(
                result.status(),
                if missing { "partial" } else { "complete" }
            );
            let control = Control::unlimited();
            let environment = Environment::new(result.prepared.inputs(), &control).unwrap();
            let mut graph = Graph::new(&control);
            graph.nodes = result.nodes.clone().into();
            graph.requests = result.prepared.requests().requests().to_vec().into();
            graph.contexts = result.contexts.clone();
            graph.frames = result.frames.clone();
            graph.iterations = result.iterations.clone();
            graph.instances = result.instances.clone();
            graph.cases = result.cases.clone();
            graph.universal_witnesses = result.universal_witnesses.clone();
            let evaluation = result.answers[4].outputs["evaluation"];
            graph.active = result.contexts[evaluation.0];
            let original = &graph.nodes[evaluation.0];
            environment.validate(&graph, original).unwrap();
            let Some(Payload::Evaluation { value, .. }) = &original.payload else {
                unreachable!()
            };
            if missing {
                assert!(value.is_none());
            } else {
                assert_eq!(
                    graph.scalar(value.unwrap()).unwrap(),
                    &Scalar::Z((-2).into())
                );
            }
            let zero = result.answers[1].outputs["value"];
            for new_value in [Some(zero), None] {
                if missing && new_value.is_none() {
                    continue;
                }
                let mut wrong = original.clone();
                let Some(Payload::Evaluation { value, parts, .. }) = &mut wrong.payload else {
                    unreachable!()
                };
                *value = new_value;
                parts[0].value = new_value;
                assert!(matches!(
                    environment.validate(&graph, &wrong),
                    Err(ValidationFailure::Internal(_))
                ));
            }
        }
    }
    #[test]
    fn rejects_answer_value_with_wrong_type_value_or_missing_evaluation() {
        let result = value_examples(false);
        let mut graph = Graph::default();
        graph.nodes = result.nodes.clone().into();
        let original = &result.answers[0];
        graph.validate_answer(original, false).unwrap();
        let subject = NodeRef(
            graph
                .nodes
                .iter()
                .position(|n| matches!(n.scalar_payload(), Some(Scalar::Subject { .. })))
                .unwrap(),
        );
        for replacement in [subject, result.answers[1].outputs["value"]] {
            let mut wrong = original.clone();
            wrong.outputs.insert("value".into(), replacement);
            assert!(matches!(
                graph.validate_answer(&wrong, false),
                Err(ValidationFailure::Internal(_))
            ));
        }
        for removed in ["value", "evaluation"] {
            let mut wrong = original.clone();
            wrong.outputs.remove(removed);
            assert!(matches!(
                graph.validate_answer(&wrong, false),
                Err(ValidationFailure::Internal(_))
            ));
        }
        let mut wrong = original.clone();
        wrong
            .outputs
            .insert("evaluation".into(), result.answers[1].outputs["evaluation"]);
        assert!(matches!(
            graph.validate_answer(&wrong, false),
            Err(ValidationFailure::Internal(_))
        ));
    }
    #[test]
    fn rejects_answer_output_from_a_different_check_evaluation() {
        let result = value_examples(false);
        let mut graph = Graph::default();
        graph.nodes = result.nodes.clone().into();
        let original = &result.answers[5];
        graph.validate_answer(original, true).unwrap();
        let mut wrong = original.clone();
        wrong
            .outputs
            .insert("evaluation".into(), result.answers[2].outputs["evaluation"]);
        assert!(matches!(
            graph.validate_answer(&wrong, true),
            Err(ValidationFailure::Internal(_))
        ));
        let mut wrong = original.clone();
        wrong
            .outputs
            .insert("value".into(), result.answers[2].outputs["value"]);
        assert!(matches!(
            graph.validate_answer(&wrong, true),
            Err(ValidationFailure::Internal(_))
        ));
        let mut wrong = result.answers[2].clone();
        wrong.claim = original.claim;
        wrong
            .outputs
            .insert("proposition".into(), original.claim.unwrap());
        assert!(matches!(
            graph.validate_answer(&wrong, false),
            Err(ValidationFailure::Internal(_))
        ));
    }
    #[test]
    fn rejects_evidence_from_a_different_law_or_without_the_counterexample() {
        // 両Lawがtrueを返す同じ入力で、先行aの証拠を後続bへ差し替える。
        // 型・既出性・判断値を保ち、異なるLaw適用への帰属だけを壊す。
        let result = example_with_count("2");
        let graph = rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        for answer in &result.answers {
            assert_eq!(answer.status, Decision::Established);
            let Some(Payload::Evaluation {
                value: Some(value), ..
            }) = &result.nodes[answer.outputs["evaluation"].0].payload
            else {
                unreachable!()
            };
            assert_eq!(graph.scalar(*value).unwrap(), &Scalar::Bool(true));
        }
        let claim = result.answers[1].claim.unwrap();
        let foreign = result.answers[0].evidence[0];
        assert!(foreign.0 < claim.0, "異Law証拠は対象より既出である");
        assert_eq!(result.nodes[foreign.0].ty, NodeType::Evidence);
        assert!(matches!(
            result.nodes[foreign.0].payload,
            Some(Payload::EvaluationEvidence { .. })
        ));
        assert!(!result.nodes[claim.0].evidence.contains(&foreign));
        recheck_mutation(&result, |nodes| {
            nodes[claim.0].evidence = vec![foreign];
            nodes[claim.0].judgment.as_mut().unwrap().evidence = vec![foreign];
        });
        graph.validate_answer(&result.answers[1], true).unwrap();
        let mut wrong = result.answers[1].clone();
        wrong.evidence = vec![foreign];
        assert!(matches!(
            graph.validate_answer(&wrong, true),
            Err(ValidationFailure::Internal(_))
        ));
        recheck_mutation(&result, |nodes| {
            nodes[claim.0].judgment.as_mut().unwrap().evidence = vec![foreign]
        });

        // count=12の元反証から既出の評価証拠だけを残し、反例の必須性を検査する。
        let result = example();
        assert_eq!(result.answers[0].status, Decision::Refuted);
        let claim = result.answers[0].claim.unwrap();
        let original = &result.nodes[claim.0];
        assert!(original.evidence.iter().any(|r| matches!(
            result.nodes[r.0].payload,
            Some(Payload::Counterexample { .. })
        )));
        let evaluation_only = original
            .evidence
            .iter()
            .copied()
            .find(|r| {
                matches!(
                    result.nodes[r.0].payload,
                    Some(Payload::EvaluationEvidence { .. })
                )
            })
            .unwrap();
        assert!(evaluation_only.0 < claim.0);
        recheck_mutation(&result, |nodes| {
            nodes[claim.0].evidence = vec![evaluation_only];
            nodes[claim.0].judgment.as_mut().unwrap().evidence = vec![evaluation_only];
        });
    }
    #[test]
    fn rejects_wrong_or_missing_integer_residual_and_residual_on_bool_equality() {
        let result = value_examples(false);
        let graph = rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let integer = result.answers[6].outputs["evaluation"];
        let boolean = result.answers[7].outputs["evaluation"];
        let Some(Payload::Evaluation { parts, .. }) = &result.nodes[integer.0].payload else {
            unreachable!()
        };
        assert_eq!(
            graph.scalar(parts[0].residual.unwrap()).unwrap(),
            &Scalar::Z((-8).into())
        );
        let Some(Payload::Evaluation { parts, .. }) = &result.nodes[boolean.0].payload else {
            unreachable!()
        };
        assert!(parts[0].residual.is_none());
        for (reference, residual) in [
            (integer, Some(result.answers[0].outputs["value"])),
            (integer, None),
            (boolean, Some(result.answers[0].outputs["value"])),
        ] {
            recheck_mutation(&result, |nodes| {
                let Some(Payload::Evaluation { parts, .. }) = &mut nodes[reference.0].payload
                else {
                    unreachable!()
                };
                parts[0].residual = residual;
            });
        }
    }
    fn example() -> ObservedEvaluation {
        example_with_count("12")
    }
    fn example_with_count(count: &str) -> ObservedEvaluation {
        let sources = InputSources::from_bytes(
            vec![include_bytes!("../../../../tests/fixtures/counter.atoms.json").to_vec()],
            include_bytes!("../../../../tests/fixtures/counter.law").to_vec(),
            include_str!("../../../../tests/fixtures/counter.archmap.json")
                .replace("\"value\": \"2\"", &format!("\"value\": \"{count}\""))
                .into_bytes(),
        );
        evaluate_observed_bytes(
            sources,
            &[
                "a=check(CountAudit.bounded,s=@v/s)",
                "b=check(CountCheck.nonnegative,s=@v/s)",
            ],
            &Control::unlimited(),
        )
        .unwrap()
    }
    #[test]
    fn rejects_forged_arithmetic_and_wrong_counterexample_operands() {
        let result = example();
        assert_eq!(result.status(), "complete");
        let arithmetic = result
            .nodes
            .iter()
            .position(|n| matches!(n.scalar_payload(), Some(Scalar::Bool(false))))
            .unwrap();
        recheck_mutation(&result, |nodes| {
            nodes[arithmetic].payload = Some(Payload::scalar(Scalar::Bool(true)))
        });
        let zero = NodeRef(
            result
                .nodes
                .iter()
                .position(|n| matches!(n.scalar_payload(), Some(Scalar::Z(n)) if n == &0.into()))
                .unwrap(),
        );
        let counterexample = result
            .nodes
            .iter()
            .position(|n| matches!(n.payload, Some(Payload::Counterexample { .. })))
            .unwrap();
        recheck_mutation(&result, |nodes| {
            let Some(Payload::Counterexample { right, .. }) = &mut nodes[counterexample].payload
            else {
                unreachable!()
            };
            *right = zero;
            // 12 <= 0 も false だが、元 body の右辺 10 と違うため拒否する。
        });
    }
    #[test]
    fn rejects_wrong_ast_child_evaluation_and_binding_identity() {
        let result = example();
        let children = result.nodes.iter().position(|n| matches!(&n.payload, Some(Payload::Evaluation { parts, .. }) if parts[0].children.len() == 2)).unwrap();
        recheck_mutation(&result, |nodes| {
            let Some(Payload::Evaluation { parts, .. }) = &mut nodes[children].payload else {
                unreachable!()
            };
            parts[0].children.swap(0, 1);
        });
        let binding = result.nodes.iter().position(|n| matches!(&n.payload, Some(Payload::Evaluation { bindings, .. }) if !bindings.is_empty())).unwrap();
        recheck_mutation(&result, |nodes| {
            let Some(Payload::Evaluation { bindings, .. }) = &mut nodes[binding].payload else {
                unreachable!()
            };
            bindings[0].name = "other".into();
        });
    }
    fn guarded_example() -> ObservedEvaluation {
        let definitions = include_str!("../../../../tests/fixtures/counter.atoms.json").replace(
            "\"fields\": [",
            "\"fields\": [{\"name\":\"enabled\",\"type\":\"Bool\",\"meaning\":\"この状態への適用が有効。\"},",
        );
        let checked = archsig_input::definition::check_definitions(&[(
            "definition0",
            definitions.as_bytes(),
        )])
        .unwrap();
        let digest = &checked.vocabularies()["Counter"].digest;
        let law = include_str!("../../../../tests/fixtures/counter.law")
            .replace("sha256:388baddb5f87b80f4448ce9be21a4800c92a11001ab356936b14b6d5fb438a11", digest)
            .replace("law optional bounded(s: State):", "view other(s: State): Bool = true;\n  law optional bounded(s: State) when s.enabled:");
        let map = include_str!("../../../../tests/fixtures/counter.archmap.json")
            .replace("sha256:388baddb5f87b80f4448ce9be21a4800c92a11001ab356936b14b6d5fb438a11", digest)
            .replace("\"value\": \"2\"", "\"value\": \"12\"")
            .replace("\"subjects\": [", "\"subjects\": [{\"id\":\"t\",\"type\":\"Counter.State\",\"origin\":\"model\"},")
            .replace("\"atoms\": [", "\"atoms\": [{\"id\":\"enabled-s\",\"subject\":\"s\",\"field\":\"Counter.State.enabled\",\"value\":true,\"origin\":\"model\"},{\"id\":\"enabled-t\",\"subject\":\"t\",\"field\":\"Counter.State.enabled\",\"value\":true,\"origin\":\"model\"},{\"id\":\"count-t\",\"subject\":\"t\",\"field\":\"Counter.State.count\",\"value\":\"12\",\"origin\":\"model\"},");
        evaluate_observed_bytes(
            InputSources::from_bytes(
                vec![definitions.into_bytes()],
                law.into_bytes(),
                map.into_bytes(),
            ),
            &[
                "x=evaluate(CountAudit.other,s=@v/s)",
                "s=check(CountAudit.bounded,s=@v/s)",
                "t=check(CountAudit.bounded,s=@v/t)",
            ],
            &Control::unlimited(),
        )
        .unwrap()
    }
    #[test]
    fn rejects_false_guard_value_and_unrelated_guard_occurrence() {
        let result = guarded_example();
        assert_eq!(result.status(), "complete");
        let instance = result
            .nodes
            .iter()
            .position(|n| matches!(n.payload, Some(Payload::LawInstance { .. })))
            .unwrap();
        let guard = result.nodes[instance].arguments[1];
        let Some(Payload::Evaluation {
            value: Some(value), ..
        }) = &result.nodes[guard.0].payload
        else {
            unreachable!()
        };
        let value = *value;
        recheck_mutation(&result, |nodes| {
            nodes[value.0].payload = Some(Payload::scalar(Scalar::Bool(false)))
        });
        let unrelated = result.answers[0].outputs["evaluation"];
        let Some(Payload::Evaluation {
            value: Some(literal_true),
            expression,
            ..
        }) = &result.nodes[unrelated.0].payload
        else {
            unreachable!()
        };
        let (literal_true, expression) = (*literal_true, *expression);
        recheck_mutation(&result, |nodes| {
            let Some(Payload::Evaluation { value, parts, .. }) = &mut nodes[guard.0].payload else {
                unreachable!()
            };
            *value = Some(literal_true);
            parts[0].value = Some(literal_true);
            // true の型・payload だけでは元 enabled Atom の根拠を代用できない。
        });
        recheck_mutation(&result, |nodes| nodes[instance].arguments[1] = unrelated);
        recheck_mutation(&result, |nodes| {
            nodes[instance].arguments[1] = unrelated;
            let Some(Payload::LawInstance { guard, .. }) = &mut nodes[instance].payload else {
                unreachable!()
            };
            *guard = Some(expression);
            // 同じ true でも明記されたguardと異なる出現は使えない。
        });
    }

    // 正常導出を全registry・元Request・context付きで先に再構築し、別の不足による
    // 拒否を負例の成功に数えない。改変は実nodeへ適用し、復元も元順に再検査する。
    fn recheck_mutation(result: &ObservedEvaluation, mutate: impl FnOnce(&mut [Node])) {
        assert_eq!(result.contexts.len(), result.nodes.len());
        assert!(!result.prepared.requests().requests().is_empty());
        rebuild_for_origin_and_support_recheck(result, &result.nodes)
            .expect("改変前の全導出は元Request/context付きで再検査できる");
        let mut changed = result.nodes.clone();
        mutate(&mut changed);
        assert_ne!(changed, result.nodes, "負例は実際に導出を変更する");
        assert!(
            matches!(
                rebuild_for_origin_and_support_recheck(result, &changed),
                Err(ValidationFailure::Internal(_))
            ),
            "正常導出との差で生じる改変を元入力再検査が拒否する"
        );
        rebuild_for_origin_and_support_recheck(result, &result.nodes)
            .expect("復元後の全導出も再検査できる");
    }

    fn rebuild_for_origin_and_support_recheck(
        result: &ObservedEvaluation,
        nodes: &[Node],
    ) -> Result<Graph, ValidationFailure> {
        let control = Control::unlimited();
        let environment = Environment::with_requests(
            result.prepared.inputs(),
            result.prepared.requests().requests(),
            &control,
        )
        .map_err(ValidationFailure::from)?;
        let mut graph = Graph::new(&control);
        graph.requests = result.prepared.requests().requests().to_vec().into();
        graph.checked_answers = result.answers.iter().cloned().enumerate().collect();
        graph.frames = result.frames.clone();
        graph.iterations = result.iterations.clone();
        graph.instances = result.instances.clone();
        graph.cases = result.cases.clone();
        graph.universal_witnesses = result.universal_witnesses.clone();
        for (index, node) in nodes.iter().enumerate() {
            graph.active = result.contexts.get(index).copied().unwrap_or_default();
            environment.validate(&graph, node)?;
            graph.push(node.clone())?;
        }
        Ok(graph)
    }

    #[test]
    fn rejects_complete_answer_substitution_against_its_request() {
        let result = value_examples(false);
        assert_eq!(result.status(), "complete");
        let graph = rebuild_for_origin_and_support_recheck(&result, &result.nodes)
            .expect("改変前の全nodeは元順の入力照合とGraph検査を通る");
        let control = Control::unlimited();
        let environment = Environment::new(result.prepared.inputs(), &control).unwrap();
        let requests = result.prepared.requests().requests();
        for (request, answer) in requests.iter().zip(&result.answers) {
            environment
                .validate_answer(&graph, request, answer)
                .expect("元Requestとその正しいAnswerの組は総合検査を通る");
        }
        let amount = &result.answers[0];
        let zero = &result.answers[1];
        assert_eq!(amount.id, "amount");
        assert_eq!(zero.id, "zero");
        assert_eq!(amount.scope, zero.scope);
        assert_eq!(amount.status, zero.status);
        assert_eq!(
            graph.scalar(amount.outputs["value"]).unwrap(),
            &Scalar::Z(2.into())
        );
        assert_eq!(
            graph.scalar(zero.outputs["value"]).unwrap(),
            &Scalar::Z(0.into())
        );
        let mut wrong = amount.clone();
        wrong.outputs = zero.outputs.clone();
        // valueとEvaluationの双方は正しいzeroの組。id/status/scopeはamountのまま。
        assert_eq!(wrong.id, amount.id);
        assert_eq!(wrong.status, amount.status);
        assert_eq!(wrong.scope, amount.scope);
        assert!(
            matches!(
                environment.validate_answer(&graph, &requests[0], &wrong),
                Err(ValidationFailure::Internal(_))
            ),
            "正しい別宣言の出力ペアを元Requestの回答にできない"
        );
        let mut wrong_id = amount.clone();
        wrong_id.id = zero.id.clone();
        assert!(
            matches!(
                environment.validate_answer(&graph, &requests[0], &wrong_id),
                Err(ValidationFailure::Internal(_))
            ),
            "元式が同じでもAnswer.idは選択Requestへ帰属する"
        );

        let guarded = guarded_example();
        assert_eq!(guarded.status(), "complete");
        let graph = rebuild_for_origin_and_support_recheck(&guarded, &guarded.nodes)
            .expect("二つの明示束縛もともに有効な入力と導出である");
        let environment = Environment::new(guarded.prepared.inputs(), &control).unwrap();
        let requests = guarded.prepared.requests().requests();
        for (request, answer) in requests.iter().zip(&guarded.answers) {
            environment
                .validate_answer(&graph, request, answer)
                .unwrap();
        }
        let first = &guarded.answers[1];
        let second = &guarded.answers[2];
        assert_eq!(first.id, "s");
        assert_eq!(second.id, "t");
        assert_eq!(first.status, Decision::Refuted);
        assert_eq!(first.status, second.status);
        assert_eq!(first.scope, second.scope);
        assert_eq!(requests[1].declaration(), requests[2].declaration());
        assert_ne!(requests[1].arguments, requests[2].arguments);
        let mut wrong_binding = first.clone();
        wrong_binding.outputs = second.outputs.clone();
        wrong_binding.claim = second.claim;
        wrong_binding.evidence = second.evidence.clone();
        wrong_binding.reasons = second.reasons.clone();
        assert!(
            matches!(
                environment.validate_answer(&graph, &requests[1], &wrong_binding),
                Err(ValidationFailure::Internal(_))
            ),
            "同じ宣言/値/判断でも別subjectへの明示束縛の回答を流用できない"
        );
    }

    #[test]
    fn rejects_self_consistent_removal_of_body_support_and_counterexample_facts() {
        let result = example();
        assert_eq!(result.status(), "complete");
        let original = rebuild_for_origin_and_support_recheck(&result, &result.nodes)
            .expect("改変前Counter12の全導出は元順で再検査できる");
        let answer = &result.answers[0];
        assert_eq!(answer.status, Decision::Refuted);
        let body = answer.outputs["evaluation"];
        let claim = answer.claim.unwrap();
        let Some(Payload::Proposition { instance }) = &result.nodes[claim.0].payload else {
            panic!("元のclaimはLawInstanceを指す命題");
        };
        let instance = *instance;
        let Some(Payload::LawInstance { guard, .. }) = &result.nodes[instance.0].payload else {
            unreachable!()
        };
        assert!(
            guard.is_none(),
            "明示guardを介さないbody支持の経路を検査する"
        );
        let Some(Payload::Evaluation {
            value: Some(value),
            parts,
            ..
        }) = &result.nodes[body.0].payload
        else {
            panic!("比較bodyは値と元の子評価を保持する");
        };
        assert_eq!(original.scalar(*value).unwrap(), &Scalar::Bool(false));
        assert!(!parts[0].children.is_empty());
        let count_fact = result.nodes[body.0]
            .support
            .materialize_for_test()
            .into_iter()
            .find(|f| {
                f.field.as_deref() == Some("Counter.State.count")
                    && f.atom.as_deref() == Some("count")
            })
            .expect("元bodyはcount=12の実在Atomを使用する")
            .clone();
        let mut changed = result.nodes.clone();
        let mut affected = vec![body.0, instance.0, claim.0];
        affected.extend(answer.evidence.iter().map(|r| r.0));
        affected.sort_unstable();
        affected.dedup();
        let (mut evaluation_evidence, mut counterexample) = (false, false);
        for index in affected {
            assert!(
                changed[index]
                    .support
                    .materialize_for_test()
                    .contains(&count_fact)
            );
            changed[index].support.materialize_mut_for_test().clear();
            match &mut changed[index].payload {
                Some(Payload::EvaluationEvidence { .. }) => evaluation_evidence = true,
                Some(Payload::Counterexample {
                    left, right, facts, ..
                }) => {
                    counterexample = true;
                    assert_eq!(original.scalar(*left).unwrap(), &Scalar::Z(12.into()));
                    assert_eq!(original.scalar(*right).unwrap(), &Scalar::Z(10.into()));
                    assert!(facts.contains(&count_fact));
                    facts.clear();
                }
                _ => {}
            }
        }
        assert!(evaluation_evidence && counterexample);
        // 子値・子Evaluationには元支持を残す。bodyと全下流を空へ揃えただけである。
        assert!(parts[0].children.iter().any(|r| {
            changed[r.0]
                .support
                .materialize_for_test()
                .contains(&count_fact)
        }));
        assert!(
            matches!(
                rebuild_for_origin_and_support_recheck(&result, &changed),
                Err(ValidationFailure::Internal(_))
            ),
            "body/instance/証拠/命題の自己一致だけで元count支持を削除できない"
        );

        // Law適用経路に限らず、値を返すamountも元field読取りの支持を省略できない。
        let values = value_examples(false);
        assert_eq!(values.status(), "complete");
        rebuild_for_origin_and_support_recheck(&values, &values.nodes)
            .expect("改変前のamountも全nodeを元順で再検査できる");
        let mut changed = values.nodes.clone();
        let amount = values.answers[0].outputs["evaluation"];
        assert!(
            changed[amount.0]
                .support
                .materialize_for_test()
                .into_iter()
                .any(|f| f.field.as_deref() == Some("Counter.State.count"))
        );
        changed[amount.0].support.materialize_mut_for_test().clear();
        assert!(
            matches!(
                rebuild_for_origin_and_support_recheck(&values, &changed),
                Err(ValidationFailure::Internal(_))
            ),
            "evaluateの通常値でも元fieldの使用事実を失えない"
        );
    }

    #[test]
    fn accepts_two_hop_reference_with_distinct_scalar_leaf_and_expression_scopes() {
        let definitions = r#"{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0",
      "vocabularies":[{"semantics":"archsig/0.6.0","namespace":"Counter","version":"1",
      "dependencies":[],"declarations":[{"kind":"entity","name":"Counter.State","meaning":"次の状態への参照を持つ。",
      "parameters":[],"fields":[{"name":"count","type":"Z","meaning":"保持する件数。"},
      {"name":"next","type":["Ref","Counter.State"],"meaning":"次に参照する状態。"}],"alignments":[]}]}]}"#;
        let checked = archsig_input::definition::check_definitions(&[(
            "definition0",
            definitions.as_bytes(),
        )])
        .unwrap();
        let digest = &checked.vocabularies()["Counter"].digest;
        let law = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Follow {{
  use vocabulary Counter version "1" digest "{digest}";
  view amount(s: State): Z = ((s.next).next).count;
}}
"#
        );
        let map = format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0",
      "vocabularies":[{{"namespace":"Counter","version":"1","digest":"{digest}"}}],
      "sources":[{{"id":"source","uri":"urn:fixture:two-hop","revision":"r1","digest":"sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}}],
      "origins":[
        {{"id":"seen","mode":"observed","method":"参照を観測する。","locations":[{{"source":"source","path":"state.model","span":[0,4]}}]}},
        {{"id":"plan","mode":"proposed","method":"次の参照を提示する。","locations":[],"note":"提案する状態tの参照先をuとする。"}},
        {{"id":"model","mode":"specification","method":"末尾状態を提示する。","locations":[],"note":"仕様状態uの件数は7。"}}],
      "snapshots":[
        {{"id":"v","origin":"seen","subjects":[{{"id":"s","type":"Counter.State","origin":"seen"}}],
          "atoms":[{{"id":"next-s","subject":"s","field":"Counter.State.next","value":["w","t"],"origin":"seen"}}]}},
        {{"id":"w","origin":"plan","subjects":[{{"id":"t","type":"Counter.State","origin":"plan"}}],
          "atoms":[{{"id":"next-t","subject":"t","field":"Counter.State.next","value":["x","u"],"origin":"plan"}}]}},
        {{"id":"x","origin":"model","subjects":[{{"id":"u","type":"Counter.State","origin":"model"}}],
          "atoms":[{{"id":"count-u","subject":"u","field":"Counter.State.count","value":"7","origin":"model"}}]}}]}}"#
        );
        let control = Control::unlimited();
        let result = evaluate_observed_bytes(
            InputSources::from_bytes(
                vec![definitions.as_bytes().to_vec()],
                law.into_bytes(),
                map.into_bytes(),
            ),
            &["n=evaluate(Follow.amount,s=@v/s)"],
            &control,
        )
        .expect("各snapshot内のmodeを一致させた三入力は有効");
        assert_eq!(result.status(), "complete");
        let answer = &result.answers[0];
        assert_eq!(answer.status, Decision::Established);
        let graph = rebuild_for_origin_and_support_recheck(&result, &result.nodes)
            .expect("異なる実由来を持つ二hopの全nodeを元順で再検査できる");
        let value = answer.outputs["value"];
        assert_eq!(graph.scalar(value).unwrap(), &Scalar::Z(7.into()));
        let leaf = &graph.nodes[value.0];
        assert!(matches!(
            &leaf.rule,
            Rule::Input {
                kind: "atom",
                location: Location::ArchMap { .. }
            } | Rule::FieldValue {
                kind: "atom",
                location: Some(Location::ArchMap { .. })
            }
        ));
        let set = |values: &[&str]| {
            values
                .iter()
                .map(|s| (*s).to_owned())
                .collect::<std::collections::BTreeSet<_>>()
        };
        assert_eq!(leaf.scope.readings, set(&["Follow"]));
        // Scalarは明示束縛sと実際に読んだu.countの原始leafに帰属する。
        assert_eq!(leaf.scope.snapshots, set(&["v", "x"]));
        assert_eq!(leaf.scope.modes, set(&["observed", "specification"]));
        assert!(!leaf.scope.completions);
        assert!(
            leaf.support
                .materialize_for_test()
                .into_iter()
                .any(|f| f.snapshot == "x"
                    && f.subject == "u"
                    && f.field.as_deref() == Some("Counter.State.count")
                    && f.atom.as_deref() == Some("count-u"))
        );
        let evaluation = &graph.nodes[answer.outputs["evaluation"].0];
        let Some(Payload::Evaluation {
            value: evaluated, ..
        }) = &evaluation.payload
        else {
            panic!("元の二hop式を持つEvaluation");
        };
        assert_eq!(*evaluated, Some(value));
        // 式全体は経由したw/tの提案originも根拠に含む。
        assert_eq!(evaluation.scope.snapshots, set(&["v", "w", "x"]));
        assert_eq!(
            evaluation.scope.modes,
            set(&["observed", "proposed", "specification"])
        );
        assert_eq!(answer.scope, evaluation.scope);
        assert_ne!(leaf.scope, evaluation.scope);
        for (snapshot, subject, atom, field) in [
            ("v", "s", "next-s", "Counter.State.next"),
            ("w", "t", "next-t", "Counter.State.next"),
            ("x", "u", "count-u", "Counter.State.count"),
        ] {
            assert!(
                evaluation
                    .support
                    .materialize_for_test()
                    .into_iter()
                    .any(|f| f.snapshot == snapshot
                        && f.subject == subject
                        && f.atom.as_deref() == Some(atom)
                        && f.field.as_deref() == Some(field))
            );
        }
        let environment = Environment::new(result.prepared.inputs(), &control).unwrap();
        environment
            .validate_answer(&graph, &result.prepared.requests().requests()[0], answer)
            .expect("Scalar leafと式全体のScopeが異なる正常Answerも総合検査を通る");
    }
    fn ac2_private_guard_example(gate: Option<bool>, body: Option<bool>) -> ObservedEvaluation {
        let definitions = r#"{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0",
      "vocabularies":[{"semantics":"archsig/0.6.0","namespace":"Signal","version":"1",
      "dependencies":[],"declarations":[{"kind":"entity","name":"Signal.Cell","meaning":"二つのBool値を保持する対象。",
      "parameters":[],"fields":[{"name":"gate","type":"Bool","meaning":"適用条件。"},
      {"name":"payload","type":"Bool","meaning":"検査する値。"}],"alignments":[]}]}]}"#;
        let checked = archsig_input::definition::check_definitions(&[(
            "definition0",
            definitions.as_bytes(),
        )])
        .unwrap();
        let digest = &checked.vocabularies()["Signal"].digest;
        let law = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {{
  use vocabulary Signal version "1" digest "{digest}";
  view yes(item: Cell): Bool = true;
  view no(item: Cell): Bool = false;
  view zero(item: Cell): Z = 0;
  law required condition(item: Cell) when item.gate: item.payload;
}}
"#
        );
        let mut atoms = vec![];
        for subject in ["s", "t"] {
            for (field, value) in [("gate", gate), ("payload", body)] {
                if let Some(value) = value {
                    atoms.push(format!(r#"{{"id":"{subject}-{field}","subject":"{subject}","field":"Signal.Cell.{field}","value":{value},"origin":"model"}}"#));
                }
            }
        }
        let atoms = atoms.join(",");
        let map = format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0",
      "vocabularies":[{{"namespace":"Signal","version":"1","digest":"{digest}"}}],"sources":[],
      "origins":[{{"id":"model","mode":"specification","method":"二つの対象を提示する。","locations":[],"note":"Bool条件と値の小さい仕様モデル。"}}],
      "snapshots":[{{"id":"v","origin":"model","subjects":[{{"id":"s","type":"Signal.Cell","origin":"model"}},{{"id":"t","type":"Signal.Cell","origin":"model"}}],"atoms":[{atoms}]}}]}}"#
        );
        let control = Control::unlimited();
        evaluate_observed_bytes(
            InputSources::from_bytes(
                vec![definitions.as_bytes().to_vec()],
                law.into_bytes(),
                map.into_bytes(),
            ),
            &[
                "yes=evaluate(R.yes,item=@v/s)",
                "no=evaluate(R.no,item=@v/s)",
                "zero=evaluate(R.zero,item=@v/s)",
                "s=check(R.condition,item=@v/s)",
                "t=check(R.condition,item=@v/t)",
            ],
            &control,
        )
        .unwrap()
    }

    #[test]
    fn rejects_false_guard_applicability_conditional_value_and_bool_residual_forgery() {
        let result = ac2_private_guard_example(Some(false), Some(false));
        assert_eq!(result.status(), "complete");
        let graph = rebuild_for_origin_and_support_recheck(&result, &result.nodes)
            .expect("false guardの正規DAGを元順で再buildできる");
        let answer = result.answers.iter().find(|a| a.id == "s").unwrap();
        assert_eq!(answer.status, Decision::Established);
        let root = answer.outputs["evaluation"];
        let Some(Payload::Evaluation {
            value: Some(value),
            applicability,
            ..
        }) = &result.nodes[root.0].payload
        else {
            panic!("条件付き評価")
        };
        assert_eq!(*applicability, "not_applicable");
        assert_eq!(graph.scalar(*value).unwrap(), &Scalar::Bool(true));
        let mut changed = result.nodes.clone();
        changed[value.0].payload = Some(Payload::scalar(Scalar::Bool(false)));
        assert!(
            matches!(
                rebuild_for_origin_and_support_recheck(&result, &changed),
                Err(ValidationFailure::Internal(_))
            ),
            "同じ構成入力でも含意Scalarの値を偽装できない"
        );
        for claimed in ["applicable", "undetermined"] {
            let mut changed = result.nodes.clone();
            let Some(Payload::Evaluation { applicability, .. }) = &mut changed[root.0].payload
            else {
                unreachable!()
            };
            *applicability = claimed;
            assert!(
                matches!(
                    rebuild_for_origin_and_support_recheck(&result, &changed),
                    Err(ValidationFailure::Internal(_))
                ),
                "false guardの実評価に反するapplicabilityを拒否する"
            );
        }
        let false_value = result
            .answers
            .iter()
            .find(|a| a.id == "no")
            .unwrap()
            .outputs["value"];
        let mut changed = result.nodes.clone();
        let Some(Payload::Evaluation { value, .. }) = &mut changed[root.0].payload else {
            unreachable!()
        };
        *value = Some(false_value);
        assert!(
            matches!(
                rebuild_for_origin_and_support_recheck(&result, &changed),
                Err(ValidationFailure::Internal(_))
            ),
            "非適用Lawをraw falseの反証へ変換できない"
        );
        let zero = result
            .answers
            .iter()
            .find(|a| a.id == "zero")
            .unwrap()
            .outputs["value"];
        let mut changed = result.nodes.clone();
        let Some(Payload::Evaluation { parts, .. }) = &mut changed[root.0].payload else {
            unreachable!()
        };
        assert!(parts.iter().all(|p| p.residual.is_none()));
        parts[0].residual = Some(zero);
        assert!(
            matches!(
                rebuild_for_origin_and_support_recheck(&result, &changed),
                Err(ValidationFailure::Internal(_))
            ),
            "一般BoolへZ残差を捏造できない"
        );
    }

    #[test]
    fn rejects_conditional_guard_and_body_from_different_explicit_bindings() {
        let result = ac2_private_guard_example(Some(false), Some(false));
        assert_eq!(result.status(), "complete");
        rebuild_for_origin_and_support_recheck(&result, &result.nodes)
            .expect("二つの正規明示束縛のDAG");
        let first = result.answers.iter().find(|a| a.id == "s").unwrap().outputs["evaluation"];
        let second = result.answers.iter().find(|a| a.id == "t").unwrap().outputs["evaluation"];
        let Some(Payload::Evaluation {
            parts: other_parts, ..
        }) = &result.nodes[first.0].payload
        else {
            panic!("guard/bodyの各原式評価")
        };
        for part in [0, 1] {
            let mut changed = result.nodes.clone();
            let Some(Payload::Evaluation { parts, .. }) = &mut changed[second.0].payload else {
                unreachable!()
            };
            assert_eq!(parts[part].location, other_parts[part].location);
            assert!(!other_parts[part].children.is_empty());
            assert!(
                other_parts[part]
                    .children
                    .iter()
                    .all(|child| child.0 < second.0)
            );
            parts[part].children = other_parts[part].children.clone();
            // 元式span・値が同じでも別subjectのguard/bodyを同じLaw適用へ混ぜない。
            assert!(matches!(
                rebuild_for_origin_and_support_recheck(&result, &changed),
                Err(ValidationFailure::Internal(_))
            ));
        }
    }

    #[test]
    fn rejects_determinate_values_or_judgments_for_missing_guard_and_false_body() {
        let result = ac2_private_guard_example(None, Some(false));
        assert_eq!(result.status(), "partial");
        let graph = rebuild_for_origin_and_support_recheck(&result, &result.nodes)
            .expect("未観測guardとfalse bodyの正規DAGを再buildできる");
        let answer_index = result.answers.iter().position(|a| a.id == "s").unwrap();
        let answer = &result.answers[answer_index];
        assert_eq!(answer.status, Decision::Undetermined);
        let Signature::Law { body, .. } =
            &result.prepared.inputs().law().declarations()["R.condition"].signature
        else {
            unreachable!()
        };
        let body_span = result.prepared.inputs().law().exprs()[*body].span;
        let original:Vec<_>=result.nodes.iter().enumerate().filter_map(|(index,node)| {
            let context=result.contexts[index];
            if context.request!=answer_index || context.case.is_some() || context.frame.is_some() || context.instance.is_some() || context.iteration.is_some() {return None;}
            if !matches!(&node.payload,Some(Payload::Evaluation {..})) {return None;}
            let instance=*node.arguments.first()?;
            (matches!(&result.nodes[instance.0].payload,Some(Payload::LawInstance {name,body,..}) if name=="R.condition" && matches!(&result.nodes[body.0].payload,Some(Payload::Expression {location:Location::Law {span},..}) if *span==body_span))).then_some(NodeRef(index))
        }).collect();
        assert_eq!(original.len(), 1, "unique observed conditional application");
        let root = original[0];
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=root.0]).unwrap();
        let Some(Payload::Evaluation {
            value,
            applicability,
            ..
        }) = &result.nodes[root.0].payload
        else {
            panic!("条件付き評価")
        };
        assert!(value.is_none());
        assert_eq!(*applicability, "undetermined");
        for id in ["yes", "no"] {
            let replacement = result.answers.iter().find(|a| a.id == id).unwrap().outputs["value"];
            let mut changed = result.nodes.clone();
            let Some(Payload::Evaluation { value, .. }) = &mut changed[root.0].payload else {
                unreachable!()
            };
            *value = Some(replacement);
            assert!(
                matches!(
                    rebuild_for_origin_and_support_recheck(&result, &changed),
                    Err(ValidationFailure::Internal(_))
                ),
                "補完で真偽が異なるLawへ確定値を補えない"
            );
        }
        let control = Control::unlimited();
        let environment = Environment::new(result.prepared.inputs(), &control).unwrap();
        environment
            .validate_answer(
                &graph,
                &result.prepared.requests().requests()[answer_index],
                answer,
            )
            .unwrap();
        for status in [Decision::Established, Decision::Refuted] {
            let mut wrong = answer.clone();
            wrong.status = status;
            assert!(matches!(
                environment.validate_answer(
                    &graph,
                    &result.prepared.requests().requests()[answer_index],
                    &wrong
                ),
                Err(ValidationFailure::Internal(_))
            ));
        }
    }
    fn scalar_operation_private_example() -> ObservedEvaluation {
        let definitions=include_str!("../../../../tests/fixtures/counter.atoms.json").replace("\"fields\": [",
        "\"fields\": [{\"name\":\"other\",\"type\":\"Z\",\"meaning\":\"第二整数。\"},{\"name\":\"p\",\"type\":\"Bool\",\"meaning\":\"第一条件。\"},{\"name\":\"q\",\"type\":\"Bool\",\"meaning\":\"第二条件。\"},");
        let checked = archsig_input::definition::check_definitions(&[(
            "definition0",
            definitions.as_bytes(),
        )])
        .unwrap();
        let digest = &checked.vocabularies()["Counter"].digest;
        let law = include_str!("../../../../tests/fixtures/counter.law")
            .replace(
                "sha256:388baddb5f87b80f4448ce9be21a4800c92a11001ab356936b14b6d5fb438a11",
                digest,
            )
            .replace(
                "view amount(s: State): Z = s.count;",
                r#"view amount(s: State): Z = s.count;
          view total(s: State): Z = s.count + s.other;
          view difference(s: State): Z = s.count - s.other;
          view product(s: State): Z = s.count * s.other;
          view foreign_add(s: State): Z = s.count + 1;
          view foreign_subtract(s: State): Z = s.count - 1;
          view foreign_product(s: State): Z = s.count * 1;
          view add_zero(s: State): Z = s.count + 0;
          view disjunction(s: State): Bool = s.p or s.q;
          view conjunction(s: State): Bool = s.p and s.q;
          view consequence(s: State): Bool = s.p implies s.q;
          view yes(s: State): Bool = true;
          view no(s: State): Bool = false;
          law required computed(s: State): s.count + s.other = 10;"#,
            );
        let mut additions=vec![r#"{"id":"other","subject":"s","field":"Counter.State.other","value":"3","origin":"model"}"#.to_owned()];
        for (field, value) in [("p", false), ("q", true)] {
            additions.push(format!(r#"{{"id":"{field}","subject":"s","field":"Counter.State.{field}","value":{value},"origin":"model"}}"#));
        }
        let additions = additions.join(",");
        let map = include_str!("../../../../tests/fixtures/counter.archmap.json")
            .replace(
                "sha256:388baddb5f87b80f4448ce9be21a4800c92a11001ab356936b14b6d5fb438a11",
                digest,
            )
            .replace("\"value\": \"2\"", "\"value\": \"7\"")
            .replace(
                "件数が2である仕様モデル。",
                "件数と条件を提示する仕様モデル。",
            )
            .replace("\"atoms\": [", &format!("\"atoms\": [{additions},"));
        let control = Control::unlimited();
        evaluate_observed_bytes(
            InputSources::from_bytes(
                vec![definitions.into_bytes()],
                law.into_bytes(),
                map.into_bytes(),
            ),
            &[
                "yes=evaluate(CountCheck.yes,s=@v/s)",
                "no=evaluate(CountCheck.no,s=@v/s)",
                "total=evaluate(CountCheck.total,s=@v/s)",
                "difference=evaluate(CountCheck.difference,s=@v/s)",
                "product=evaluate(CountCheck.product,s=@v/s)",
                "add_zero=evaluate(CountCheck.add_zero,s=@v/s)",
                "or_value=evaluate(CountCheck.disjunction,s=@v/s)",
                "and_value=evaluate(CountCheck.conjunction,s=@v/s)",
                "imp_value=evaluate(CountCheck.consequence,s=@v/s)",
                "computed=check(CountCheck.computed,s=@v/s)",
            ],
            &control,
        )
        .unwrap()
    }

    #[test]
    fn rejects_arithmetic_value_and_commutative_argument_substitution() {
        let result = scalar_operation_private_example();
        assert_eq!(result.status(), "complete");
        let graph = rebuild_for_origin_and_support_recheck(&result, &result.nodes)
            .expect("正常な整数演算DAGを元順で再buildする");
        for (id, expected) in [("total", 10), ("difference", 4), ("product", 21)] {
            let reference = result.answers.iter().find(|a| a.id == id).unwrap().outputs["value"];
            assert_eq!(
                graph.scalar(reference).unwrap(),
                &Scalar::Z(expected.into())
            );
            let mut changed = result.nodes.clone();
            changed[reference.0].payload = Some(Payload::scalar(Scalar::Z(99.into())));
            assert!(
                matches!(
                    rebuild_for_origin_and_support_recheck(&result, &changed),
                    Err(ValidationFailure::Internal(_))
                ),
                "元ASTと入力に反する整数値を拒否する"
            );
        }
        let sum = result
            .answers
            .iter()
            .find(|a| a.id == "total")
            .unwrap()
            .outputs["value"];
        let mut changed = result.nodes.clone();
        assert_eq!(changed[sum.0].arguments.len(), 2);
        assert_ne!(
            graph.scalar(changed[sum.0].arguments[0]).unwrap(),
            graph.scalar(changed[sum.0].arguments[1]).unwrap()
        );
        changed[sum.0].arguments.swap(0, 1);
        // 7+3=3+7で値10は同じでも、元の左右fieldの出現と既出Ref identityは異なる。
        assert!(
            matches!(
                rebuild_for_origin_and_support_recheck(&result, &changed),
                Err(ValidationFailure::Internal(_))
            ),
            "可換な値だけの一致で元ASTの左右を置換できない"
        );
    }

    #[test]
    fn finite_law_parameter_family_rechecks_normal_scalar_prefix_and_source() {
        let result = evaluate_observed_bytes(
            numeric_recheck_fixture(&[], "law required every(b: Bool): b or not b;"),
            &["family=check(Calc.every)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        assert_eq!(result.answers[0].status, Decision::Established);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let evaluation = result.answers[0].outputs["evaluation"];
        let Some(Payload::Evaluation {
            value: Some(value), ..
        }) = &result.nodes[evaluation.0].payload
        else {
            panic!("whole value")
        };
        assert!(value.0 < evaluation.0);
        let prefix = &result.nodes[..=value.0];
        rebuild_for_origin_and_support_recheck(&result, prefix).unwrap();
        let mut changed = prefix.to_vec();
        let source=changed.iter().position(|n| matches!(&n.payload,Some(Payload::Expression {parameters,..}) if !parameters.is_empty())).unwrap();
        let Some(Payload::Expression { parameters, .. }) = &mut changed[source].payload else {
            unreachable!()
        };
        parameters[0].0 = "other".into();
        rejects_named_prefix(&result, &changed);
    }

    fn finite_family_example(body: &str, asks: &[&str], missing: bool) -> ObservedEvaluation {
        evaluate_observed_bytes(
            numeric_recheck_fixture(if missing { &["p"] } else { &[] }, body),
            asks,
            &quiet(),
        )
        .unwrap()
    }
    fn family_whole(result: &ObservedEvaluation, request: usize) -> (usize, usize, Vec<NodeRef>) {
        let evaluation = result.answers[request].outputs["evaluation"].0;
        let Some(Payload::Evaluation { parts, .. }) = &result.nodes[evaluation].payload else {
            panic!("whole Evaluation")
        };
        (
            result.nodes[evaluation].arguments[0].0,
            result.nodes[evaluation].arguments[1].0,
            parts[0].children.clone(),
        )
    }

    #[test]
    fn finite_law_families_recheck_products_rows_guards_and_coverage() {
        let result = finite_family_example(
            "law required product(a: Bool,b: Bool): a or not a; law required guarded(b: Bool,s: Sample) when b: s.p; law required skipped(b: Bool,s: Sample) when false: s.p;",
            &[
                "product=check(Calc.product)",
                "guarded=check(Calc.guarded,s=@v/sample)",
                "skipped=check(Calc.skipped,s=@v/sample)",
            ],
            false,
        );
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        assert_eq!(result.answers[1].status, Decision::Refuted);
        assert_eq!(result.answers[2].status, Decision::Established);
        // 偽のguardのrowは適用外として本体を評価しない。
        let (_, _, skiprows) = family_whole(&result, 2);
        assert!(!skiprows.is_empty());
        for row in skiprows {
            let Some(Payload::Evaluation {
                applicability,
                parts,
                ..
            }) = &result.nodes[row.0].payload
            else {
                unreachable!()
            };
            assert_eq!(*applicability, "not_applicable");
            assert!(parts[1].value.is_none() && parts[1].children.is_empty());
        }
        // 網羅の再検査の代表: 網羅証拠の件数を減らすと核が拒否する。
        let mut changed = result.nodes.clone();
        let proof = result.answers[0]
            .evidence
            .iter()
            .find(|r| {
                matches!(
                    result.nodes[r.0].payload,
                    Some(Payload::FiniteExhaustion { .. })
                )
            })
            .unwrap()
            .0;
        let Some(Payload::FiniteExhaustion { checked, .. }) = &mut changed[proof].payload else {
            unreachable!()
        };
        *checked -= 1;
        rejects_named_prefix(&result, &changed);
    }
    #[test]
    fn finite_law_families_keep_empty_domain_scope_and_unused_guard_bodies() {
        let sources = numeric_recheck_fixture(
            &["p"],
            "law required empty(e:Empty,b:Bool): e = e; law required skipped(b:Bool,s:Sample) when false: s.p; law required sets(s:Set<Bool>):s=s;",
        );
        let old = archsig_input::definition::check_definitions(&[(
            "definition0",
            sources.definitions()[0].bytes(),
        )])
        .unwrap();
        let definitions=String::from_utf8(sources.definitions()[0].bytes().to_vec()).unwrap().replace("\"declarations\":[", "\"declarations\":[{\"kind\":\"entity\",\"name\":\"Numeric.Empty\",\"meaning\":\"空の対象族。\",\"parameters\":[],\"fields\":[],\"alignments\":[]},");
        let new = archsig_input::definition::check_definitions(&[(
            "definition0",
            definitions.as_bytes(),
        )])
        .unwrap();
        let old_digest = &old.vocabularies()["Numeric"].digest;
        let new_digest = &new.vocabularies()["Numeric"].digest;
        let law = String::from_utf8(sources.law().bytes().to_vec())
            .unwrap()
            .replace(old_digest, new_digest);
        let map = String::from_utf8(sources.archmap().bytes().to_vec())
            .unwrap()
            .replace(old_digest, new_digest);
        let result = evaluate_observed_bytes(
            InputSources::from_bytes(
                vec![definitions.into_bytes()],
                law.into_bytes(),
                map.into_bytes(),
            ),
            &[
                "empty=check(Calc.empty)",
                "skipped=check(Calc.skipped,s=@v/sample)",
                "sets=check(Calc.sets)",
            ],
            &quiet(),
        )
        .unwrap();
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let (template, domain, rows) = family_whole(&result, 0);
        assert!(rows.is_empty());
        assert!(result.nodes[domain].scope.snapshots.contains("v"));
        assert_eq!(result.nodes[template].arguments.len(), 2);
        let proof = result.answers[0].evidence[0];
        assert!(
            matches!(&result.nodes[proof.0].payload,Some(Payload::FiniteExhaustion {checked:0,instances,..}) if instances.is_empty())
        );
        let mut changed = result.nodes[..=proof.0].to_vec();
        changed[domain].scope.snapshots.clear();
        rejects_named_prefix(&result, &changed);
        assert!(result.answers[1].reasons.is_empty());
        let (_, _, rows) = family_whole(&result, 1);
        assert_eq!(rows.len(), 2);
        for row in rows {
            let Some(Payload::Evaluation { parts, .. }) = &result.nodes[row.0].payload else {
                unreachable!()
            };
            assert!(parts[1].children.is_empty() && parts[1].value.is_none());
        }

        assert!(result.answers[1].evidence.iter().any(|r|matches!(&result.nodes[r.0].payload,Some(Payload::FiniteExhaustion {checked:2,instances,..}) if instances.len()==2)));
        let display = result
            .nodes
            .iter()
            .enumerate()
            .find_map(|(i, n)| {
                matches!(n.scalar_payload(),Some(Scalar::Set {items,..}) if items.len()==2)
                    .then_some(i)
            })
            .unwrap();
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=display]).unwrap();
        let mut reordered = result.nodes.clone();
        let Some(Scalar::Set { items, .. }) = reordered[display].scalar_payload_mut() else {
            unreachable!()
        };
        items.reverse();
        rebuild_for_origin_and_support_recheck(&result, &reordered).unwrap();

        let unknown = finite_family_example(
            "law required uncertain(s:Sample) when s.p:false; law required ensured(s:Sample) when s.p:true;",
            &[
                "uncertain=check(Calc.uncertain)",
                "ensured=check(Calc.ensured)",
            ],
            true,
        );
        assert_eq!(unknown.status(), "partial", "{:?}", unknown.issues);
        assert_eq!(unknown.answers[0].status, Decision::Undetermined);
        assert_eq!(unknown.answers[1].status, Decision::Established);
        rebuild_for_origin_and_support_recheck(&unknown, &unknown.nodes).unwrap();
        // 元観測の条件付き族を、補完後の回答rootと区別して元宣言・Contextから選ぶ。
        let original_rows = |request, name: &str| {
            let Signature::Law { body, .. } =
                &unknown.prepared.inputs().law().declarations()[name].signature
            else {
                unreachable!()
            };
            let span = unknown.prepared.inputs().law().exprs()[*body].span;
            let candidates: Vec<_> = unknown.nodes.iter().enumerate().filter_map(|(index,node)| {
                let context=unknown.contexts[index];
                if context.request!=request || context.case.is_some() || context.frame.is_some()
                    || context.instance.is_some() || context.iteration.is_some() {return None;}
                let Some(Payload::Evaluation {expression,parts,..})=&node.payload else {return None;};
                let instance=*node.arguments.first()?;
                let Some(Payload::LawInstance {name:actual,body:source,..})=&unknown.nodes[instance.0].payload else {return None;};
                if actual!=name || source!=expression {return None;}
                assert!(matches!(&unknown.nodes[source.0].payload,Some(Payload::Expression {location:Location::Law {span:actual},parameters,..}) if *actual==span && parameters.len()==1 && parameters[0].0=="s"));
                Some(parts[0].children.clone())
            }).collect();
            assert_eq!(candidates.len(), 1, "unique original whole family: {name}");
            candidates.into_iter().next().unwrap()
        };
        // The uncertain family needs both Bool completions. The ensured family
        // retains its original whole-family proof, even with a missing guard.
        let ensured_root = &unknown.nodes[unknown.answers[1].outputs["evaluation"].0];
        assert!(!matches!(
            unknown.nodes[ensured_root.arguments[0].0].payload,
            Some(Payload::CompletionSeed { .. })
        ));
        assert!(!unknown.cases.iter().any(|case| case.caller.request == 1));
        assert!(unknown.answers[1].evidence.iter().any(|reference|
            matches!(&unknown.nodes[reference.0].payload,
                Some(Payload::FiniteExhaustion { checked: 1, instances, .. }) if instances.len() == 1)));
        for (request, name) in [(0, "Calc.uncertain")] {
            let evaluation = &unknown.nodes[unknown.answers[request].outputs["evaluation"].0];
            assert!(matches!(
                &unknown.nodes[evaluation.arguments[0].0].payload,
                Some(Payload::CompletionSeed { .. })
            ));
            let Some(Payload::Evaluation { parts, .. }) = &evaluation.payload else {
                unreachable!()
            };
            let cases = &parts[0].children;
            assert_eq!(cases.len(), 2);
            let mut values = Vec::new();
            for case in cases {
                let context = unknown.contexts[case.0];
                assert_eq!(context.request, request);
                assert!(
                    context.case.is_some()
                        && context.frame.is_none()
                        && context.instance.is_none()
                        && context.iteration.is_none()
                );
                let whole = &unknown.nodes[case.0];
                assert!(
                    matches!(&unknown.nodes[whole.arguments[0].0].payload,Some(Payload::LawInstance {name:actual,..}) if actual==name)
                );
                let Some(Payload::Evaluation {
                    parts,
                    value: Some(value),
                    ..
                }) = &whole.payload
                else {
                    panic!("known whole family in completion")
                };
                assert_eq!(parts[0].children.len(), 1);
                let Scalar::Bool(value) = data_scalar_at(&unknown, value.0) else {
                    unreachable!()
                };
                values.push(*value);
                let propositions: Vec<_> = unknown
                    .nodes
                    .iter()
                    .enumerate()
                    .filter_map(|(i, node)| {
                        (unknown.contexts[i] == context
                            && matches!(&node.payload, Some(Payload::Proposition { .. }))
                            && node.arguments.get(1) == Some(case))
                        .then_some(node)
                    })
                    .collect();
                assert_eq!(propositions.len(), 1);
                assert_eq!(
                    propositions[0].judgment.as_ref().unwrap().status,
                    if *value {
                        Decision::Established
                    } else {
                        Decision::Refuted
                    }
                );
            }
            assert!(values.contains(&true) && values.contains(&false));
            assert!(unknown.answers[request].evidence.iter().any(|r| matches!(
                &unknown.nodes[r.0].payload,
                Some(Payload::CompletionPair { .. })
            )));
        }
        let rows = original_rows(0, "Calc.uncertain");
        assert_eq!(rows.len(), 1);
        let row = rows[0].0;
        let Some(Payload::Evaluation {
            expression,
            parts,
            value,
            applicability,
            ..
        }) = &unknown.nodes[row].payload
        else {
            unreachable!()
        };
        assert_eq!(*applicability, "undetermined");
        assert!(value.is_none());
        assert_eq!(parts.len(), 2);
        assert_eq!(parts[0].children.len(), 1);
        assert_eq!(parts[1].children.len(), 1);
        assert!(matches!(
            unknown.nodes[expression.0].payload,
            Some(Payload::Transform { .. })
        ));
        rebuild_for_origin_and_support_recheck(&unknown, &unknown.nodes[..=row]).unwrap();
        let Some(Payload::LawInstance { body: raw_body, .. }) =
            &unknown.nodes[unknown.nodes[row].arguments[0].0].payload
        else {
            unreachable!()
        };
        let mut changed = unknown.nodes[..=row].to_vec();
        let Some(Payload::Transform { operands, .. }) = &mut changed[expression.0].payload else {
            unreachable!()
        };
        operands[0] = *raw_body;
        changed[expression.0].arguments[0] = *raw_body;
        rejects_named_prefix(&unknown, &changed);
        let ensured = original_rows(1, "Calc.ensured");
        let ensured = ensured[0].0;
        let Some(Payload::Evaluation {
            expression: target,
            value: Some(scalar),
            ..
        }) = &unknown.nodes[ensured].payload
        else {
            unreachable!()
        };
        rebuild_for_origin_and_support_recheck(&unknown, &unknown.nodes[..=scalar.0]).unwrap();
        let Some(Payload::Evaluation {
            bindings: foreign, ..
        }) = &unknown.nodes[row].payload
        else {
            unreachable!()
        };
        rebuild_for_origin_and_support_recheck(&unknown, &unknown.nodes[..=target.0]).unwrap();
        let mut changed = unknown.nodes[..=target.0].to_vec();
        let Some(Payload::Transform { bindings, .. }) = &mut changed[target.0].payload else {
            unreachable!()
        };
        assert_ne!(bindings[0].value, foreign[0].value);
        bindings[0].value = foreign[0].value;
        *changed[target.0].arguments.last_mut().unwrap() = foreign[0].value;
        rejects_named_prefix(&unknown, &changed);
    }

    #[test]
    fn finite_law_family_actual_domain_product_row_evidence_and_recheck_stops() {
        use archsig_input::result::Signal;
        use std::{
            cell::{Cell, RefCell},
            rc::Rc,
        };
        let sources = numeric_recheck_fixture(
            &["p"],
            "view seed():Z = 7; view hole(s:Sample):Bool = s.p; law required prior(b:Bool):false; law required current(a:Bool,b:Bool):true;",
        );
        let asks = [
            "seed=evaluate(Calc.seed)",
            "prior=check(Calc.prior)",
            "hole=evaluate(Calc.hole,s=@v/sample)",
            "current=check(Calc.current)",
            "later=evaluate(Calc.seed)",
        ];
        let normal_control = quiet();
        let prepared = prepare_observed(sources.clone(), &asks, &normal_control).unwrap();
        let target = prepared.inputs().law().declarations()["Calc.current"].span;
        let context = super::super::call::Context {
            request: 3,
            frame: None,
            iteration: None,
            instance: None,
            case: None,
        };
        let progress = Rc::new(RefCell::new(Vec::new()));
        let observed = progress.clone();
        let normal = evaluate_observed_with_validator(
            prepared,
            &normal_control,
            |environment, graph, request, answer| {
                environment.validate_answer(graph, request, answer)?;
                if request.id == "hole" {
                    let observed = observed.clone();
                    data::observe_iterations(move |span, actual, phase, index| {
                        if span == target && actual == context && phase.starts_with("family_") {
                            observed.borrow_mut().push((phase, index));
                        }
                    });
                }
                Ok(())
            },
        );
        data::clear_iteration_observer();
        let normal = normal.unwrap();
        assert_eq!(normal.status(), "partial", "{:?}", normal.issues);
        assert_eq!(normal.answers[1].status, Decision::Refuted);
        assert_eq!(normal.answers[3].status, Decision::Established);
        let normal_wire = normal.wire();
        let Json::Obj(ref normal_fields) = normal_wire else {
            unreachable!()
        };
        let Json::Arr(normal_answers) = &normal_fields["answers"] else {
            unreachable!()
        };
        // 五つの実phaseの一点ずつ。全phase×停止種別×位置の走査はしない。
        for (phase, position) in [
            ("family_enum", 1),
            ("family_product", 1),
            ("family_row", 1),
            ("family_exhaustion", 0),
            ("family_recheck", 1),
        ] {
            let baseline: Vec<_> = progress
                .borrow()
                .iter()
                .filter_map(|(actual, index)| (*actual == phase).then_some(*index))
                .collect();
            assert!(baseline.contains(&position), "{phase}: {baseline:?}");
            if position == 1 {
                assert!(baseline.starts_with(&[0, 1]), "{phase}: {baseline:?}");
            }
            let expected = Signal::Term;
            let armed = Rc::new(Cell::new(false));
            let probes = Rc::new(Cell::new(0));
            let frozen = Rc::new(Cell::new(None));
            let (arm, count, freeze) = (armed.clone(), probes.clone(), frozen.clone());
            let control = Control::new(move |checkpoint| {
                count.set(count.get() + 1);
                if arm.replace(false) {
                    assert_eq!(checkpoint, Checkpoint::FiniteIteration);
                    assert!(freeze.replace(Some(count.get())).is_none());
                    Some(Signal::Term)
                } else {
                    None
                }
            });
            let prepared = prepare_observed(sources.clone(), &asks, &control).unwrap();
            let seen = Rc::new(RefCell::new(Vec::new()));
            let observed = seen.clone();
            let stopped = evaluate_observed_with_validator(
                prepared,
                &control,
                |environment, graph, request, answer| {
                    environment.validate_answer(graph, request, answer)?;
                    if request.id == "hole" {
                        let (armed, observed) = (armed.clone(), observed.clone());
                        data::observe_iterations(move |span, actual, operation, index| {
                            if span == target && actual == context && operation == phase {
                                observed.borrow_mut().push(index);
                                if index == position {
                                    armed.set(true);
                                }
                            }
                        });
                    }
                    Ok(())
                },
            );
            data::clear_iteration_observer();
            let stopped = stopped.unwrap();
            assert_eq!(seen.borrow().last(), Some(&position), "{phase}");
            assert_eq!(
                stopped.status(),
                "interrupted",
                "{phase}: {:?}",
                stopped.issues
            );
            assert_eq!(control.stop_reason(), Some(expected));
            let wire = stopped.wire();
            let Json::Obj(ref fields) = wire else {
                unreachable!()
            };
            let Json::Arr(answers) = &fields["answers"] else {
                unreachable!()
            };
            assert_eq!(&answers[..3], &normal_answers[..3], "{phase}");
            assert_eq!(stopped.answers[3].status, Decision::Undetermined);
            assert!(stopped.answers[3].claim.is_none() && stopped.answers[3].evidence.is_empty());
            if phase == "family_exhaustion" {
                assert!(stopped.answers[3].outputs.contains_key("evaluation"));
            } else {
                assert!(stopped.answers[3].outputs.is_empty());
            }
            assert!(stopped.answers[4].outputs.is_empty());
            for answer in &stopped.answers[3..] {
                let reason = answer
                    .reasons
                    .iter()
                    .find(|r| matches!(&r.kind,ReasonKind::Stop(actual) if actual==&expected))
                    .unwrap();
                let expected_wire = expected.issue();
                let Json::Obj(ref expected_fields) = expected_wire else {
                    unreachable!()
                };
                let reason_wire = reason.wire();
                let Json::Obj(ref reason_fields) = reason_wire else {
                    unreachable!()
                };
                assert_eq!(reason_fields.get("details"), expected_fields.get("details"));
                assert!(
                    !answer
                        .reasons
                        .iter()
                        .any(|r| matches!(r.kind, ReasonKind::Internal(_)))
                );
            }
            assert!(
                stopped
                    .nodes
                    .iter()
                    .enumerate()
                    .any(|(i, n)| stopped.contexts[i].request == 1
                        && matches!(n.payload, Some(Payload::Counterexample { .. })))
            );
            assert!(
                !stopped
                    .nodes
                    .iter()
                    .enumerate()
                    .any(|(i, n)| stopped.contexts[i].request == 3
                        && matches!(n.payload, Some(Payload::FiniteExhaustion { .. })))
            );
            assert!(!stopped.contexts.iter().any(|c| c.request == 4));
            if phase == "family_row" {
                assert!(
                    stopped
                        .nodes
                        .iter()
                        .enumerate()
                        .any(|(i, n)| stopped.contexts[i].request == 3
                            && n.ty == NodeType::LawInstance)
                );
            }
            rebuild_for_origin_and_support_recheck(&stopped, &stopped.nodes).unwrap();
            let before = probes.get();
            assert_eq!(probes.get(), before);
        }
    }

    fn numeric_recheck_fixture(omitted: &[&str], body: &str) -> InputSources {
        let definitions = r#"{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0",
      "vocabularies":[{"semantics":"archsig/0.6.0","namespace":"Numeric","version":"1","dependencies":[],
      "declarations":[{"kind":"entity","name":"Numeric.Sample","meaning":"小さい数値を観測する対象。","parameters":[],
      "fields":[{"name":"q","type":"Q","meaning":"有理数。"},
      {"name":"f","type":["Fp","5"],"meaning":"五元体の値。"},
      {"name":"g","type":["Fp","7"],"meaning":"七元体の値。"},
      {"name":"t","type":["Tuple","Z","Q",["Tuple",["Fp","5"],"Z"]],"meaning":"混合した数値Tuple。"},
      {"name":"p","type":"Bool","meaning":"条件。"}],"alignments":[]}]}]}"#;
        let checked = archsig_input::definition::check_definitions(&[(
            "definition0",
            definitions.as_bytes(),
        )])
        .unwrap();
        let digest = &checked.vocabularies()["Numeric"].digest;
        let law = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Calc {{
 use vocabulary Numeric version "1" digest "{digest}";
 {body}
}}
"#
        );
        let atoms = [
        ("q", r#"["-2","3"]"#),
        ("f", r#""4""#),
        ("g", r#""4""#),
        ("t", r#"["-2",["1","2"],["4","3"]]"#),
        ("p", "false"),
    ].into_iter().filter(|(name, _)| !omitted.contains(name)).map(|(name, value)| {
        format!(r#"{{"id":"{name}","subject":"sample","field":"Numeric.Sample.{name}","value":{value},"origin":"values"}}"#)
    }).collect::<Vec<_>>().join(",");
        let map = format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0",
      "vocabularies":[{{"namespace":"Numeric","version":"1","digest":"{digest}"}}],
      "sources":[{{"id":"scan","uri":"urn:fixture:numeric-values","revision":"r1","digest":"sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}}],
      "origins":[{{"id":"base","mode":"observed","method":"対象を観測する。","locations":[{{"source":"scan","path":"state.model","span":[0,1]}}]}},
      {{"id":"values","mode":"observed","method":"数値と条件を観測する。","locations":[{{"source":"scan","path":"values.model","span":[2,5]}}]}}],
      "snapshots":[{{"id":"v","origin":"base","subjects":[{{"id":"sample","type":"Numeric.Sample","origin":"base"}}],"atoms":[{atoms}]}}]}}"#
        );
        InputSources::from_bytes(
            vec![definitions.as_bytes().to_vec()],
            law.into_bytes(),
            map.into_bytes(),
        )
    }

    #[test]
    fn ordinary_evaluation_support_keeps_exact_union_of_overlapping_children() {
        let result = evaluate_observed_bytes(
            numeric_recheck_fixture(&[], "view facts(s: Sample): (Q,Fp(5),Q) = (s.q,s.f,s.q);"),
            &["facts=evaluate(Calc.facts,s=@v/sample)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        let root = result.answers[0].outputs["evaluation"].0;
        let support = result.nodes[root].support.materialize_for_test();
        assert_eq!(support.len(), 3);
        assert_eq!(
            support
                .iter()
                .map(|f| f.field.as_deref())
                .collect::<Vec<_>>(),
            vec![None, Some("Numeric.Sample.f"), Some("Numeric.Sample.q")],
        );
        let Some(Payload::Evaluation { parts, .. }) = &result.nodes[root].payload else {
            panic!("tupleの元Evaluationがある")
        };
        assert_eq!(
            parts[0]
                .children
                .iter()
                .filter(|child| {
                    result.nodes[child.0]
                        .support
                        .materialize_for_test()
                        .contains(&support[2])
                })
                .count(),
            2,
            "同じq支持を二つの実子が使う",
        );
        for mutation in 0..4 {
            recheck_mutation(&result, |nodes| {
                let facts = nodes[root].support.materialize_mut_for_test();
                match mutation {
                    0 => {
                        facts.pop();
                    }
                    1 => {
                        let mut extra = facts[0].clone();
                        extra.subject = "other".into();
                        facts.push(extra);
                        facts.sort();
                    }
                    2 => {
                        facts.push(facts[1].clone());
                    }
                    3 => facts.swap(0, 1),
                    _ => unreachable!(),
                }
            });
        }
    }

    fn numeric_recheck_example() -> ObservedEvaluation {
        evaluate_observed_bytes(
            numeric_recheck_fixture(
                &[],
                r#"
 view q(s: Sample): Q = s.q + rat(5,6);
 view f(s: Sample): Fp(5) = s.f + 3;
 view t(s: Sample): (Z,Q,(Fp(5),Z)) = -s.t;
 view projected(s: Sample): Fp(5) = s.t.2.0;
 view foreign(s: Sample): Q = rat(5,6) + s.q;
 law required equal_q(s: Sample): s.q = rat(1,3);
 law required equal_f(s: Sample): s.f = 1;
 law required equal_t(s: Sample): s.t = (0,rat(1,2),(1,3));
"#,
            ),
            &[
                "foreign=evaluate(Calc.foreign,s=@v/sample)",
                "q=evaluate(Calc.q,s=@v/sample)",
                "f=evaluate(Calc.f,s=@v/sample)",
                "t=evaluate(Calc.t,s=@v/sample)",
                "project=evaluate(Calc.projected,s=@v/sample)",
                "qeq=check(Calc.equal_q,s=@v/sample)",
                "feq=check(Calc.equal_f,s=@v/sample)",
                "teq=check(Calc.equal_t,s=@v/sample)",
                "again=evaluate(Calc.q,s=@v/sample)",
            ],
            &Control::unlimited(),
        )
        .unwrap()
    }

    #[test]
    fn rejects_typed_numeric_residual_and_operand_substitution_at_prefix() {
        let result = numeric_recheck_example();
        assert_eq!(result.status(), "complete");
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        for answer in result
            .answers
            .iter()
            .filter(|a| ["qeq", "feq", "teq"].contains(&a.id.as_str()))
        {
            let evaluation = &result.nodes[answer.outputs["evaluation"].0];
            let Some(Payload::Evaluation { parts, .. }) = &evaluation.payload else {
                unreachable!()
            };
            let residual = parts.iter().find_map(|p| p.residual).unwrap();
            rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=residual.0]).unwrap();
            assert_eq!(
                result.nodes[residual.0].scope.modes,
                ["observed".to_owned()].into()
            );
            for mutation in 0..4 {
                let mut changed = result.nodes[..=residual.0].to_vec();
                match mutation {
                    0 => changed[residual.0].payload = Some(Payload::scalar(Scalar::Z(0.into()))),
                    1 => changed[residual.0].arguments.swap(0, 1),
                    2 => changed[residual.0]
                        .support
                        .materialize_mut_for_test()
                        .clear(),
                    _ => changed[residual.0].scope.modes = ["specification".to_owned()].into(),
                }
                assert!(matches!(
                    rebuild_for_origin_and_support_recheck(&result, &changed),
                    Err(ValidationFailure::Internal(_))
                ));
            }
        }
        let value = result.answers.iter().find(|a| a.id == "q").unwrap().outputs["value"];
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=value.0]).unwrap();
        let mut changed = result.nodes[..=value.0].to_vec();
        changed[value.0].arguments.swap(0, 1);
        assert!(matches!(
            rebuild_for_origin_and_support_recheck(&result, &changed),
            Err(ValidationFailure::Internal(_))
        ));
    }

    // 実read carrier/実base/Case代入の役割を、改変対象の選択前に確かめる。
    fn checked_field_inputs(
        result: &ObservedEvaluation,
        scalar: usize,
    ) -> (NodeRef, NodeRef, NodeRef, Option<NodeRef>) {
        let node = &result.nodes[scalar];
        assert!(matches!(node.rule, Rule::FieldValue { .. }));
        let [source, base, rest @ ..] = node.arguments.as_slice() else {
            panic!("field Scalarの実依存")
        };
        let [origin, actual_base] = result.nodes[source.0].arguments.as_slice() else {
            panic!("read carrierの実依存")
        };
        assert!(matches!(result.nodes[source.0].rule, Rule::FieldSource(_)));
        assert!(matches!(
            result.nodes[origin.0].rule,
            Rule::OrdinarySource(_)
        ));
        assert_eq!(actual_base, base);
        let Some(Payload::Evaluation {
            value: Some(owner), ..
        }) = &result.nodes[base.0].payload
        else {
            panic!("fieldの実base Evaluation/owner")
        };
        assert!(matches!(
            result.nodes[owner.0].scalar_payload(),
            Some(Scalar::Subject { .. })
        ));
        let assigned = match rest {
            [] => None,
            [assigned] => Some(*assigned),
            _ => panic!("field ScalarのCase代入数"),
        };
        if let Some(assigned) = assigned {
            let case = result.contexts[scalar].case.expect("補完fieldの元Case");
            assert!(result.cases[case].values.contains(&assigned));
        }
        (*source, *base, *owner, assigned)
    }

    fn lexical_alias_evaluation(result: &ObservedEvaluation, answer_id: &str) -> NodeRef {
        let answer = result.answers.iter().find(|a| a.id == answer_id).unwrap();
        let Some(Payload::Evaluation {
            bindings: expected, ..
        }) = &result.nodes[answer.outputs["evaluation"].0].payload
        else {
            unreachable!()
        };
        result
            .nodes
            .iter()
            .enumerate()
            .find_map(|(i, node)| {
                let Some(Payload::Evaluation {
                    expression,
                    bindings,
                    parts,
                    ..
                }) = &node.payload
                else {
                    return None;
                };
                let Some(Payload::Expression {
                    location: Location::Law { span },
                    ..
                }) = &result.nodes[expression.0].payload
                else {
                    return None;
                };
                (bindings == expected
                    && !parts[0].children.is_empty()
                    && &result.prepared.inputs().sources().law().bytes()[span.0..span.1] == b"x")
                    .then_some(NodeRef(i))
            })
            .unwrap()
    }

    fn original_view_evaluation_for_answer(result: &ObservedEvaluation, id: &str) -> NodeRef {
        let request = result
            .answers
            .iter()
            .position(|answer| answer.id == id)
            .unwrap();
        let declaration = result.prepared.requests().requests()[request]
            .declaration()
            .unwrap();
        let Signature::View { body, .. } =
            &result.prepared.inputs().law().declarations()[declaration].signature
        else {
            unreachable!()
        };
        let span = result.prepared.inputs().law().exprs()[*body].span;
        let candidates:Vec<_>=result.nodes.iter().enumerate().filter_map(|(index,node)| {
            let context=result.contexts[index];
            (context.request==request && context.case.is_none() && context.frame.is_none() && context.iteration.is_none() && context.instance.is_none()
                && matches!(&node.payload,Some(Payload::Evaluation {expression,..}) if matches!(&result.nodes[expression.0].payload,Some(Payload::Expression {location:Location::Law {span:actual},..}) if *actual==span)))
                .then_some(NodeRef(index))
        }).collect();
        assert_eq!(candidates.len(), 1, "unique original view root: {id}");
        candidates[0]
    }
    #[test]
    fn rejects_unknown_let_if_value_and_fabricated_lexical_binding() {
        let result = evaluate_observed_bytes(
            numeric_recheck_fixture(
                &["q", "p"],
                r#"
 view dependent(s: Sample): Q = let x = s.q in x + 1;
 view conditional(s: Sample): Q = if s.p then 2 else 3;
"#,
            ),
            &[
                "dependent=evaluate(Calc.dependent,s=@v/sample)",
                "conditional=evaluate(Calc.conditional,s=@v/sample)",
            ],
            &Control::unlimited(),
        )
        .unwrap();
        assert_eq!(result.status(), "partial");
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        for answer in &result.answers {
            assert!(!answer.outputs.contains_key("value"));
            let root = original_view_evaluation_for_answer(&result, &answer.id);
            let node = &result.nodes[root.0];
            let Some(Payload::Evaluation {
                expression,
                parts,
                value,
                ..
            }) = &node.payload
            else {
                unreachable!()
            };
            assert!(value.is_none());
            let Some(Payload::Expression { location, .. }) = &result.nodes[expression.0].payload
            else {
                unreachable!()
            };
            let mut prefix = result.nodes[..root.0].to_vec();
            rebuild_for_origin_and_support_recheck(&result, &prefix).unwrap();
            prefix.push(Node {
                ty: NodeType::Value(Type::Q),
                payload: Some(Payload::scalar(Scalar::Q(0.into(), 1.into()))),
                rule: Rule::Input {
                    kind: "law",
                    location: location.clone(),
                },
                arguments: parts[0].children.clone(),
                support: node.support.clone(),
                scope: node.scope.clone(),
                evidence: vec![],
                judgment: None,
                reasons: vec![],
            });
            assert!(matches!(
                rebuild_for_origin_and_support_recheck(&result, &prefix),
                Err(ValidationFailure::Internal(_))
            ));
        }
        let alias = lexical_alias_evaluation(&result, "dependent");
        let Some(Payload::Evaluation { expression, .. }) = &result.nodes[alias.0].payload else {
            unreachable!()
        };
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=expression.0]).unwrap();
        let mut changed = result.nodes[..=expression.0].to_vec();
        let Some(Payload::Expression { bindings, .. }) = &mut changed[expression.0].payload else {
            unreachable!()
        };
        let subject = bindings[0].clone();
        bindings.push(Binding {
            name: "x".into(),
            value: subject.value,
            ty: subject.ty,
        });
        changed[expression.0].arguments.push(subject.value);
        assert!(matches!(
            rebuild_for_origin_and_support_recheck(&result, &changed),
            Err(ValidationFailure::Internal(_))
        ));
    }

    #[test]
    fn rejects_lexical_use_relocated_to_field_or_comment_token_at_prefix() {
        let result = evaluate_observed_bytes(
            numeric_recheck_fixture(
                &[],
                "view token_case(s: Sample): Q = let q = rat(5,7) in q + // q\n s.q;",
            ),
            &["token=evaluate(Calc.token_case,s=@v/sample)"],
            &Control::unlimited(),
        )
        .unwrap();
        assert_eq!(result.status(), "complete");
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let law = result.prepared.inputs().law();
        let bytes = result.prepared.inputs().sources().law().bytes();
        let (alias, source, original_span) = result
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                let Some(Payload::Evaluation {
                    expression, parts, ..
                }) = &node.payload
                else {
                    return None;
                };
                let Some(Payload::Expression {
                    location: Location::Law { span },
                    ..
                }) = &result.nodes[expression.0].payload
                else {
                    return None;
                };
                (&bytes[span.0..span.1] == b"q" && parts[0].children.len() == 1).then_some((
                    NodeRef(index),
                    *expression,
                    *span,
                ))
            })
            .unwrap();
        let field_span = law
            .exprs()
            .iter()
            .find_map(|e| match &e.kind {
                ExprKind::Dotted(parts)
                    if parts.len() == 2 && parts[0].name == "s" && parts[1].name == "q" =>
                {
                    Some(parts[1].span)
                }
                _ => None,
            })
            .unwrap();
        let comment_start = bytes.windows(4).position(|w| w == b"// q").unwrap() + 3;
        let comment_span = (comment_start, comment_start + 1);
        assert!(source.0 < alias.0);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=source.0]).unwrap();
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=alias.0]).unwrap();
        for false_span in [field_span, comment_span] {
            assert_ne!(false_span, original_span);
            assert_eq!(&bytes[false_span.0..false_span.1], b"q");
            assert!(
                !law.exprs()
                    .iter()
                    .enumerate()
                    .any(|(id, e)| law.expr_type(id).is_some() && e.span == false_span)
            );
            assert!(!law.exprs().iter().enumerate().any(|(id,e)| law.expr_type(id).is_some() && matches!(&e.kind,ExprKind::Dotted(parts) if parts[0].span == false_span)));
            let mut changed = result.nodes[..=alias.0].to_vec();
            let Some(Payload::Expression { location, .. }) = &mut changed[source.0].payload else {
                unreachable!()
            };
            *location = Location::Law { span: false_span };
            changed[source.0].rule = Rule::Input {
                kind: "law",
                location: Location::Law { span: false_span },
            };
            let Some(Payload::Evaluation { parts, .. }) = &mut changed[alias.0].payload else {
                unreachable!()
            };
            parts[0].location = Location::Law { span: false_span };
            assert!(
                matches!(
                    rebuild_for_origin_and_support_recheck(&result, &changed),
                    Err(ValidationFailure::Internal(_))
                ),
                "同綴りのfield名/コメントをlexical使用出現へ付替えたprefixを拒否する"
            );
        }
    }

    #[test]
    fn rejects_missing_lexical_source_with_invented_free_parameter_at_prefix() {
        let result = evaluate_observed_bytes(
            numeric_recheck_fixture(
                &["q"],
                "view dependent(s: Sample): Q = let x = s.q in x + 1;",
            ),
            &["dependent=evaluate(Calc.dependent,s=@v/sample)"],
            &Control::unlimited(),
        )
        .unwrap();
        assert_eq!(result.status(), "partial");
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let alias = lexical_alias_evaluation(&result, "dependent");
        let Some(Payload::Evaluation {
            expression, value, ..
        }) = &result.nodes[alias.0].payload
        else {
            unreachable!()
        };
        assert!(value.is_none());
        assert!(matches!(
            result.nodes[expression.0].rule,
            Rule::OrdinarySource(_)
        ));
        assert!(result.nodes[alias.0].scope.completions);
        let Some(Payload::Evaluation { parts, .. }) = &result.nodes[alias.0].payload else {
            unreachable!()
        };
        assert_eq!(parts[0].children.len(), 1);
        let rhs = &result.nodes[parts[0].children[0].0];
        assert!(rhs.scope.completions);
        let missing = rhs
            .reasons
            .iter()
            .find(|reason| reason.kind == ReasonKind::Missing)
            .expect("実RHS readの元Missing");
        assert_eq!(missing.missing.len(), 1);
        assert_eq!(missing.missing[0].snapshot, "v");
        assert_eq!(missing.missing[0].subject, "sample");
        assert_eq!(missing.missing[0].atom, None);
        assert_eq!(
            missing.missing[0].field.as_deref(),
            Some("Numeric.Sample.q")
        );
        assert_eq!(missing.dependencies.len(), 1);
        assert!(missing.dependencies.iter().all(|source| matches!(
            result.nodes[source.0].rule,
            Rule::FieldSource(_)
        )
            && result.nodes[source.0].scope.completions));
        let Some(Payload::Expression {
            parameters,
            bindings,
            ..
        }) = &result.nodes[expression.0].payload
        else {
            unreachable!()
        };
        assert!(parameters.is_empty());
        assert_eq!(
            bindings.iter().map(|b| b.name.as_str()).collect::<Vec<_>>(),
            vec!["s"]
        );
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=expression.0]).unwrap();
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=alias.0]).unwrap();
        let mut changed = result.nodes[..=expression.0].to_vec();
        let Some(Payload::Expression { parameters, .. }) = &mut changed[expression.0].payload
        else {
            unreachable!()
        };
        parameters.push(("x".into(), Type::Q));
        assert!(
            matches!(
                rebuild_for_origin_and_support_recheck(&result, &changed),
                Err(ValidationFailure::Internal(_))
            ),
            "元の欠測lexical名を新たな自由parameterに変更したSourceを拒否する"
        );
    }
    use archsig_common::control::quiet;
    #[test]
    fn named_calls_reject_out_of_range_request_at_root_source_prefix() {
        let mut result = evaluate_observed_bytes(
            numeric_recheck_fixture(&[], "view one(): Z = 1; view zero(): Z = one();"),
            &["v=evaluate(Calc.zero)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(result.status(), "complete");
        assert_eq!(result.contexts[0].request, 0);
        assert_eq!(result.contexts[0].frame, None);
        assert!(matches!(
            &result.nodes[0].payload,
            Some(Payload::Expression { .. })
        ));
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..1]).unwrap();

        result.contexts[0].request = usize::MAX;
        assert!(matches!(
            rebuild_for_origin_and_support_recheck(&result, &result.nodes[..1]),
            Err(ValidationFailure::Internal(_))
        ));
    }
    fn named_call_private_example() -> ObservedEvaluation {
        evaluate_observed_bytes(
            numeric_recheck_fixture(
                &["q"],
                r#"
 view combine(x: Q, y: Q): Q = x + y;
 view retain(x: Q): Q = x;
 view unused(x: Q): Q = 7;
 view read(s: Sample): Q = s.q;
 view caller(s: Sample): Q = combine(s.q, s.q) + retain(s.q);
 view field(s: Sample): Q = read(s);
 view unknown(s: Sample): Q = retain(s.q);
 view constant(s: Sample): Q = unused(s.q);
"#,
            ),
            &[
                "unknown=evaluate(Calc.unknown,s=@v/sample)",
                "constant=evaluate(Calc.constant,s=@v/sample)",
            ],
            &quiet(),
        )
        .unwrap()
    }
    fn named_body(result: &ObservedEvaluation, frame: usize) -> usize {
        result
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                (result.contexts[index].frame == Some(frame)
                    && matches!(&node.payload, Some(Payload::Expression { .. })))
                .then_some(index)
            })
            .unwrap()
    }
    fn rejects_named_prefix(result: &ObservedEvaluation, nodes: &[Node]) {
        assert!(matches!(
            rebuild_for_origin_and_support_recheck(result, nodes),
            Err(ValidationFailure::Internal(_))
        ));
    }
    #[test]
    fn named_calls_keep_missing_formals_as_argument_evaluations_in_prefixes() {
        let result = named_call_private_example();
        assert_eq!(result.status(), "partial");
        assert!(!result.answers[0].outputs.contains_key("value"));
        assert!(result.answers[1].outputs.contains_key("value"));
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        for frame in 0..result.frames.len() {
            let source = named_body(&result, frame);
            rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=source]).unwrap();
            let Some(Payload::Expression {
                parameters,
                bindings,
                ..
            }) = &result.nodes[source].payload
            else {
                unreachable!()
            };
            assert!(parameters.is_empty() && bindings.is_empty());
            assert_eq!(
                result.nodes[source].arguments,
                vec![
                    result.frames[frame].source,
                    result.frames[frame].arguments[0]
                ]
            );
            let mut changed = result.nodes[..=source].to_vec();
            if let Some(Payload::Expression { parameters, .. }) = &mut changed[source].payload {
                parameters.push(("x".into(), Type::Q));
            }
            rejects_named_prefix(&result, &changed);
        }
        let missing_name = result
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                (result.contexts[index].frame == Some(0)
                    && matches!(&node.payload, Some(Payload::Evaluation { value: None, .. })))
                .then_some(index)
            })
            .unwrap();
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=missing_name]).unwrap();
        let mut changed = result.nodes[..=missing_name].to_vec();
        if let Some(Payload::Evaluation { parts, .. }) = &mut changed[missing_name].payload {
            parts[0].children.clear();
        }
        rejects_named_prefix(&result, &changed);
    }
    #[test]
    fn named_calls_complete_bool_ref_choices_and_keep_other_missing_at_callee_source() {
        fn inputs(unknown: bool) -> InputSources {
            let sources = numeric_recheck_fixture(
                if unknown { &["p"] } else { &[] },
                r#"
 view read(x: Sample): Q = x.q;
 view caller(s: Sample, t: Sample): Q = read(if s.p then t else s);
"#,
            );
            let map = std::str::from_utf8(sources.archmap().bytes()).unwrap().replace(
                r#"{"id":"sample","type":"Numeric.Sample","origin":"base"}"#,
                r#"{"id":"sample","type":"Numeric.Sample","origin":"base"},{"id":"other","type":"Numeric.Sample","origin":"base"}"#,
            );
            InputSources::from_bytes(
                sources
                    .definitions()
                    .iter()
                    .map(|s| s.bytes().to_vec())
                    .collect(),
                sources.law().bytes().to_vec(),
                map.into_bytes(),
            )
        }
        let normal = evaluate_observed_bytes(
            inputs(false),
            &["v=evaluate(Calc.caller,s=@v/sample,t=@v/other)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(normal.status(), "complete");
        assert!(
            matches!(normal.nodes[normal.answers[0].outputs["value"].0].scalar_payload(), Some(Scalar::Q(n,d)) if n == &(-2).into() && d == &3.into())
        );
        let sources = inputs(true);
        let law = sources.law().bytes().to_vec();
        let partial = evaluate_observed_bytes(
            sources,
            &["v=evaluate(Calc.caller,s=@v/sample,t=@v/other)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(partial.status(), "partial", "{:?}", partial.issues);
        assert_eq!(partial.answers[0].status, Decision::Undetermined);
        assert!(!partial.answers[0].outputs.contains_key("value"));
        assert!(partial.answers[0].claim.is_none());
        for (subject, field) in [
            ("sample", "Numeric.Sample.p"),
            ("other", "Numeric.Sample.q"),
        ] {
            assert!(
                partial.answers[0]
                    .reasons
                    .iter()
                    .flat_map(|r| &r.missing)
                    .any(|f| f.subject == subject && f.field.as_deref() == Some(field))
            );
        }
        let values: Vec<_> = partial
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(i, node)| {
                (partial.contexts[i].case.is_some()
                    && partial.contexts[i].frame.is_some()
                    && matches!(
                        &node.rule,
                        Rule::Input { kind: "atom", .. } | Rule::FieldValue { kind: "atom", .. }
                    )
                    && matches!(node.scalar_payload(), Some(Scalar::Q(_, _))))
                .then_some(i)
            })
            .collect();
        assert_eq!(values.len(), 1);
        let (_, _, _, assigned) = checked_field_inputs(&partial, values[0]);
        assert!(
            assigned.is_none(),
            "calleeの既知qは補完代入でなく元atomを読む"
        );
        assert!(
            matches!(partial.nodes[values[0]].scalar_payload(),Some(Scalar::Q(n,d)) if n==&(-2).into() && d==&3.into())
        );
        assert!(partial.nodes.iter().any(|node|matches!(&node.payload,Some(Payload::Expression {location:Location::Law {span},bindings,..}) if &law[span.0..span.1]==b"x.q" && bindings.iter().any(|b|b.name=="x"))));
        rebuild_for_origin_and_support_recheck(&partial, &partial.nodes).unwrap();
        rebuild_for_origin_and_support_recheck(&partial, &partial.nodes[..=values[0]]).unwrap();
        let mut changed = partial.nodes[..=values[0]].to_vec();
        changed[values[0]].scope.readings.insert("Foreign".into());
        rejects_named_prefix(&partial, &changed);
    }
    #[test]
    fn unimplemented_evaluation_retains_verified_prefix_and_stops_later_answers() {
        use crate::observed::prepare_observed;
        use archsig_input::input::InputSources;
        let sources = InputSources::from_bytes(
            vec![include_bytes!("../../../../tests/fixtures/counter.atoms.json").to_vec()],
            include_bytes!("../../../../tests/fixtures/counter.law").to_vec(),
            include_bytes!("../../../../tests/fixtures/counter.archmap.json").to_vec(),
        );
        let control = quiet();
        let prepared = prepare_observed(
            sources,
            &[
                "n=evaluate(CountCheck.amount,s=@v/s)",
                "fail=check(CountAudit.bounded,s=@v/s)",
                "last=check(CountCheck.nonnegative,s=@v/s)",
            ],
            &control,
        )
        .unwrap();
        let error = evaluate_observed_with_validator(
            prepared,
            &control,
            |environment, graph, request, answer| {
                if request.id == "fail" {
                    Err(ValidationFailure::UnsupportedExpression {
                        location: Location::Law { span: (0, 0) },
                        feature: "注入した評価経路の欠落".into(),
                    })
                } else {
                    environment.validate_answer(graph, request, answer)
                }
            },
        )
        .unwrap_err();
        assert!(
            error.wire().is_none(),
            "既存APIの未実装と数学的未決を混ぜない"
        );
        let EvaluationFailure::NotImplemented { partial, .. } = error else {
            panic!("未実装の内部失敗")
        };
        assert_eq!(partial.status(), "error");
        assert_eq!(partial.answers[0].status, Decision::Established);
        assert_eq!(
            data_scalar_at(&partial, partial.answers[0].outputs["value"].0),
            &Scalar::Z(num_bigint::BigInt::from(2))
        );
        for answer in &partial.answers[1..] {
            assert_eq!(answer.status, Decision::Undetermined);
            assert!(
                answer
                    .reasons
                    .iter()
                    .any(|r| matches!(r.kind, ReasonKind::Internal(_)))
            );
        }
    }

    #[test]
    fn named_calls_keep_unimplemented_callee_forms_distinct_from_internal_failure() {
        let normal = evaluate_observed_bytes(
            numeric_recheck_fixture(
                &[],
                r#"
 view retain(x: Bool): (Bool,Bool) = (x,x);
 view caller(s: Sample): (Bool,Bool) = retain(s.p);
"#,
            ),
            &["v=evaluate(Calc.caller,s=@v/sample)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(normal.status(), "complete");
        let value = data_scalar_at(&normal, normal.answers[0].outputs["value"].0);
        assert_eq!(value.ty(), Type::Tuple(vec![Type::Bool, Type::Bool]));
        assert_eq!(
            value,
            &Scalar::Tuple(vec![Scalar::Bool(false), Scalar::Bool(false)])
        );
        let finite = evaluate_observed_bytes(
            numeric_recheck_fixture(&[], "view quantify(): Bool = forall item: Bool. item; view caller(): Bool = quantify();"),
            &["v=evaluate(Calc.caller)"], &quiet(),
        ).unwrap();
        assert_eq!(finite.status(), "complete", "{:?}", finite.issues);
        assert_eq!(
            data_scalar_at(&finite, finite.answers[0].outputs["value"].0),
            &Scalar::Bool(false)
        );
        rebuild_for_origin_and_support_recheck(&finite, &finite.nodes).unwrap();
        let sources = numeric_recheck_fixture(
            &[],
            r#"
 view unsupported(s: Sample): Bool = forall item: Z. item=0;
 view caller(s: Sample): Bool = unsupported(s);
"#,
        );
        let law = sources.law().bytes().to_vec();
        let quantified =
            evaluate_observed_bytes(sources, &["v=evaluate(Calc.caller,s=@v/sample)"], &quiet())
                .unwrap();
        assert_eq!(quantified.status(), "complete", "{:?}", quantified.issues);
        assert_eq!(
            data_scalar_at(&quantified, quantified.answers[0].outputs["value"].0),
            &Scalar::Bool(false)
        );
        rebuild_for_origin_and_support_recheck(&quantified, &quantified.nodes).unwrap();
        let checked = quantified.prepared.inputs().law();
        let callee = &checked.declarations()["Calc.unsupported"];
        let Signature::View { body, .. } = &callee.signature else {
            unreachable!()
        };
        let span = checked.exprs()[*body].span;
        let ExprKind::Quant {
            kind: archsig_input::law::ast::QuantKind::Forall,
            var,
            split:
                archsig_input::law::ast::QuantSplit::Fixed {
                    domain: archsig_input::law::ast::QuantDomain::Type(_),
                    body: equation,
                },
        } = &checked.exprs()[*body].kind
        else {
            unreachable!()
        };
        assert_eq!(var.name, "item");
        assert_eq!(checked.quantifier_types()[*body], Some(Type::Z));
        let normalization = quantified.nodes.iter().enumerate().find_map(|(index,node)| {
            let Some(Payload::Normalization {before,..})=&node.payload else {return None};
            (quantified.contexts[index].frame.is_some()
                && matches!(&quantified.nodes[before.0].payload,
                    Some(Payload::Expression {location:Location::Law {span:actual},..}) if *actual==span))
                .then_some(index)
        }).unwrap();
        let Some(Payload::Normalization {
            before,
            after,
            steps,
        }) = &quantified.nodes[normalization].payload
        else {
            unreachable!()
        };
        let Some(Payload::Expression {
            location: Location::Law { span },
            parameters,
            ..
        }) = &quantified.nodes[before.0].payload
        else {
            unreachable!()
        };
        assert_eq!(&law[span.0..span.1], b"forall item: Z. item=0");
        assert!(parameters.is_empty(), "元forallはitemを束縛する");
        assert_eq!(data_scalar_at(&quantified, after.0), &Scalar::Bool(false));
        assert_eq!(steps.len(), 2);
        assert!(matches!(
            &quantified.nodes[steps[0].0].payload,
            Some(Payload::ParameterizedTransform {
                operation: TransformOp::Difference,
                ..
            })
        ));
        assert_eq!(
            quantified.nodes[steps[0].0].ty,
            NodeType::Expression(Type::Z)
        );
        let context = quantified.contexts[before.0];
        let frame = &quantified.frames[context.frame.unwrap()];
        assert_eq!(frame.arguments.len(), 1);
        let Some(Payload::Expression {
            location: Location::Law { span: call_span },
            ..
        }) = &quantified.nodes[frame.source.0].payload
        else {
            unreachable!()
        };
        assert_eq!(&law[call_span.0..call_span.1], b"unsupported(s)");
        let domain = quantified
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                (quantified.contexts[index] == context
                    && matches!(&node.payload, Some(Payload::TypeDomain { ty: Type::Z }))
                    && node.arguments == [*before])
                .then_some(index)
            })
            .unwrap();
        assert!(matches!(&quantified.nodes[domain].rule,
            Rule::Input {kind:"law",location:Location::Law {span}} if *span==var.span));
        let ExprKind::Binary { lhs, rhs, .. } = &checked.exprs()[*equation].kind else {
            unreachable!()
        };
        for original in [*body, *equation, *lhs, *rhs] {
            assert!(quantified.nodes.iter().enumerate().any(|(index,node)| {
                quantified.contexts[index]==context
                    && matches!(&node.payload,Some(Payload::Expression {location:Location::Law {span},..})
                        if *span==checked.exprs()[original].span)
            }), "calleeの元AST出現を保持する");
        }
        let whole = quantified
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                (matches!(&node.payload,Some(Payload::Evaluation {expression,value:Some(value),..})
                if expression==before && value==after)
                    && node.evidence == [NodeRef(normalization)])
                .then_some(index)
            })
            .unwrap();
        assert!(
            quantified.nodes[whole]
                .scope
                .quantifiers
                .iter()
                .any(|quantifier| {
                    quantifier.name == var.name
                        && quantifier.ty == Type::Z
                        && quantifier.occurrence == var.span
                        && quantifier.domain == Some(NodeRef(domain))
                        && quantifier.context == Some(context)
                })
        );
        for target in [domain, steps[0].0, normalization, whole] {
            rebuild_for_origin_and_support_recheck(&quantified, &quantified.nodes[..=target])
                .unwrap();
        }
        let sources = numeric_recheck_fixture(
            &[],
            r#"
 view unsupported(s: Sample): Bool = exists item: Z. item=0;
 view caller(s: Sample): Bool = unsupported(s);
"#,
        );
        let law = sources.law().bytes().to_vec();
        let quantified =
            evaluate_observed_bytes(sources, &["v=evaluate(Calc.caller,s=@v/sample)"], &quiet())
                .unwrap();
        assert_eq!(quantified.status(), "partial");
        assert_eq!(quantified.answers[0].status, Decision::Undetermined);
        assert!(!quantified.answers[0].outputs.contains_key("value"));
        let reason = quantified.answers[0]
            .reasons
            .iter()
            .find(|reason| {
                matches!(&reason.kind, ReasonKind::UnsupportedAlgorithm {
                question: QuestionKind::Evaluate, operand_types, ..
            } if operand_types == &[Type::Z])
            })
            .unwrap();
        let Some(Location::Law { span }) = reason.location else {
            panic!()
        };
        assert_eq!(&law[span.0..span.1], b"exists item: Z. item=0");
        let [source] = reason.dependencies.as_slice() else {
            panic!()
        };
        assert_eq!(
            quantified.nodes[source.0].ty,
            NodeType::Expression(Type::Bool)
        );
        assert!(quantified.nodes.iter().any(|node| matches!(
            &node.payload,
            Some(Payload::TypeDomain { ty: Type::Z })
        ) && node.arguments == [*source]));
        rebuild_for_origin_and_support_recheck(&quantified, &quantified.nodes).unwrap();
    }
    #[test]
    fn named_calls_reject_equal_atom_from_another_field_at_scalar_prefix() {
        let original = numeric_recheck_fixture(
            &[],
            r#"
 view read(x: Sample): Q = x.q;
 view caller(s: Sample): Q = read(s);
"#,
        );
        let original_definition = std::str::from_utf8(original.definitions()[0].bytes()).unwrap();
        let definition = original_definition.replace(
            r#"{"name":"q","type":"Q","meaning":"有理数。"}"#,
            r#"{"name":"q","type":"Q","meaning":"有理数。"},{"name":"q2","type":"Q","meaning":"別の有理数。"}"#,
        );
        assert_ne!(definition, original_definition);
        let old = archsig_input::definition::check_definitions_controlled(
            &[("definition0", original_definition.as_bytes())],
            &quiet(),
        )
        .unwrap();
        let new = archsig_input::definition::check_definitions_controlled(
            &[("definition0", definition.as_bytes())],
            &quiet(),
        )
        .unwrap();
        let (old_digest, new_digest) = (
            &old.vocabularies()["Numeric"].digest,
            &new.vocabularies()["Numeric"].digest,
        );
        let law = std::str::from_utf8(original.law().bytes())
            .unwrap()
            .replace(old_digest, new_digest);
        let map = std::str::from_utf8(original.archmap().bytes()).unwrap().replace(old_digest, new_digest).replace(
            r#""atoms":["#,
            r#""atoms":[{"id":"q2","subject":"sample","field":"Numeric.Sample.q2","value":["-2","3"],"origin":"values"},"#,
        );
        let result = evaluate_observed_bytes(
            InputSources::from_bytes(
                vec![definition.into_bytes()],
                law.into_bytes(),
                map.into_bytes(),
            ),
            &["v=evaluate(Calc.caller,s=@v/sample)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(result.status(), "complete");
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let scalar = result
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                (result.contexts[index].frame == Some(0)
                    && matches!(node.scalar_payload(), Some(Scalar::Q(_, _))))
                .then_some(index)
            })
            .unwrap();
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=scalar]).unwrap();
        let field = result.prepared.inputs().archmap().snapshots()[0].subjects[0]
            .fields
            .iter()
            .find(|f| f.name == "Numeric.Sample.q2")
            .unwrap();
        let Slot::Known { pointer, atom, .. } = &field.slot else {
            unreachable!()
        };
        let mut changed = result.nodes[..=scalar].to_vec();
        changed[scalar].rule = Rule::Input {
            kind: "atom",
            location: Location::ArchMap {
                pointer: pointer.clone(),
                span: None,
            },
        };
        changed[scalar].support = vec![Fact::from(archsig_input::archmap::FactData {
            snapshot: "v".into(),
            subject: "sample".into(),
            field: Some(field.name.clone()),
            atom: Some(atom.clone()),
        })]
        .into();
        // 同型同値・同owner・同Scopeでも、元callee field x.qをq2へ変えない。
        rejects_named_prefix(&result, &changed);
    }
    #[test]
    fn named_calls_read_distinct_field_names_from_two_ref_entity_types() {
        let definitions = r#"{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0",
 "vocabularies":[{"semantics":"archsig/0.6.0","namespace":"Owners","version":"1","dependencies":[],"declarations":[
 {"kind":"entity","name":"Owners.First","meaning":"第一の対象。","parameters":[],"fields":[{"name":"a","type":"Q","meaning":"第一の値。"}],"alignments":[]},
 {"kind":"entity","name":"Owners.Second","meaning":"第二の対象。","parameters":[],"fields":[{"name":"b","type":"Q","meaning":"第二の値。"}],"alignments":[]}]}]}"#;
        let checked = archsig_input::definition::check_definitions_controlled(
            &[("definition0", definitions.as_bytes())],
            &quiet(),
        )
        .unwrap();
        let digest = &checked.vocabularies()["Owners"].digest;
        let law = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
 reading Calc {{ use vocabulary Owners version "1" digest "{digest}";
 view read(x: First, y: Second): Q = x.a+y.b;
 view caller(x: First, y: Second): Q = read(x,y);
 }}"#
        );
        let map = format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0",
 "vocabularies":[{{"namespace":"Owners","version":"1","digest":"{digest}"}}],
 "sources":[{{"id":"scan","uri":"urn:fixture:two-field-owners","revision":"r1","digest":"sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}}],
 "origins":[{{"id":"base","mode":"observed","method":"二つの対象を観測する。","locations":[{{"source":"scan","path":"two-owners.model","span":[0,2]}}]}}],
 "snapshots":[{{"id":"v","origin":"base","subjects":[{{"id":"first","type":"Owners.First","origin":"base"}},{{"id":"second","type":"Owners.Second","origin":"base"}}],
 "atoms":[{{"id":"a","subject":"first","field":"Owners.First.a","value":["1","2"],"origin":"base"}},{{"id":"b","subject":"second","field":"Owners.Second.b","value":["1","3"],"origin":"base"}}]}}]}}"#
        );
        let result = evaluate_observed_bytes(
            InputSources::from_bytes(
                vec![definitions.as_bytes().to_vec()],
                law.into_bytes(),
                map.into_bytes(),
            ),
            &["v=evaluate(Calc.caller,x=@v/first,y=@v/second)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(
            result.status(),
            "complete",
            "異なるownerの無関係field候補で失敗しない: {:?}",
            result.issues
        );
        let value = result.answers[0].outputs["value"];
        assert!(
            matches!(result.nodes[value.0].scalar_payload(), Some(Scalar::Q(n,d)) if n == &5.into() && d == &6.into())
        );
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let scalar = result.nodes.iter().enumerate().find_map(|(index, node)| (result.contexts[index].frame == Some(0) && matches!(&node.rule, Rule::Input {kind: "atom", location: Location::ArchMap {pointer, ..}} | Rule::FieldValue {kind: "atom", location: Some(Location::ArchMap {pointer, ..})} if pointer.ends_with("/atoms/1/value"))).then_some(index)).unwrap();
        let (_, _, _, assigned) = checked_field_inputs(&result, scalar);
        assert!(assigned.is_none());
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=scalar]).unwrap();
    }
    #[test]
    fn named_parameter_name_token_checkpoint_preserves_original_stop_through_driver() {
        use archsig_input::result::Signal;
        use std::{
            cell::{Cell, RefCell},
            rc::Rc,
        };
        let sources = numeric_recheck_fixture(
            &["p"],
            r#"
 view retain(x: Bool): Bool = x;
 view seed(s: Sample): Q = s.q;
 view missing(s: Sample): Bool = s.p;
 view current(s: Sample): Bool = retain(s.p);
 view later(s: Sample): Q = s.q;
"#,
        );
        let asks = [
            "seed=evaluate(Calc.seed,s=@v/sample)",
            "missing=evaluate(Calc.missing,s=@v/sample)",
            "current=evaluate(Calc.current,s=@v/sample)",
            "later=evaluate(Calc.later,s=@v/sample)",
        ];
        let baseline_control = quiet();
        let prepared = prepare_observed(sources.clone(), &asks, &baseline_control).unwrap();
        let Signature::View { body, .. } =
            &prepared.inputs().law().declarations()["Calc.retain"].signature
        else {
            unreachable!()
        };
        let parameter_span = prepared.inputs().law().exprs()[*body].span;
        assert_eq!(
            &sources.law().bytes()[parameter_span.0..parameter_span.1],
            b"x"
        );
        let normal = evaluate_observed(prepared, &baseline_control).unwrap();
        assert_eq!(normal.status(), "partial");
        let Json::Obj(ref normal_wire) = normal.wire() else {
            unreachable!()
        };
        let Json::Arr(normal_answers) = &normal_wire["answers"] else {
            unreachable!()
        };
        assert_eq!(normal.answers[0].status, Decision::Established);
        let graph = rebuild_for_origin_and_support_recheck(&normal, &normal.nodes).unwrap();
        assert_eq!(
            graph.scalar(normal.answers[0].outputs["value"]).unwrap(),
            &Scalar::Q((-2).into(), 3.into())
        );
        let parameter_evaluation = normal
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                (normal.contexts[index].request == 2
                    && normal.contexts[index].frame == Some(0)
                    && normal.contexts[index].case.is_none()
                    && matches!(&node.payload, Some(Payload::Evaluation { expression, .. })
                        if matches!(&normal.nodes[expression.0].payload,
                            Some(Payload::Expression { location: Location::Law { span }, .. }) if *span == parameter_span)))
                .then_some(index)
            })
            .unwrap();
        rebuild_for_origin_and_support_recheck(&normal, &normal.nodes[..=parameter_evaluation])
            .unwrap();
        let Some(Payload::Evaluation { parts, value, .. }) =
            &normal.nodes[parameter_evaluation].payload
        else {
            unreachable!()
        };
        assert_eq!(
            parts[0].location,
            Location::Law {
                span: parameter_span
            }
        );
        assert_eq!(parts[0].children.len(), 1);
        assert!(value.is_none());
        let target_context = super::super::call::Context {
            request: 2,
            frame: Some(0),
            iteration: None,
            instance: None,
            case: None,
        };
        let mut problems = Vec::new();
        let expected = Signal::Term;
        let armed = Rc::new(Cell::new(false));
        let probes = Rc::new(Cell::new(0));
        let frozen = Rc::new(Cell::new(None));
        let seen = Rc::new(RefCell::new(Vec::new()));
        let (probe_armed, probe_count, at_stop) = (armed.clone(), probes.clone(), frozen.clone());
        let control = Control::new(move |point| {
            probe_count.set(probe_count.get() + 1);
            if probe_armed.replace(false) {
                assert_eq!(point, Checkpoint::FiniteIteration);
                assert!(
                    at_stop.replace(Some(probe_count.get())).is_none(),
                    "同じ既存tick一箇所だけへ注入する"
                );
                return Some(Signal::Term);
            }
            None
        });
        let prepared = prepare_observed(sources.clone(), &asks, &control).unwrap();
        let result = evaluate_observed_with_validator(
            prepared,
            &control,
            |environment, graph, request, answer| {
                // 元のvalidatorを通した先行欠測Answerの後に、同じEnvironmentを観測する。
                environment.validate_answer(graph, request, answer)?;
                if request.id == "missing" {
                    assert!(
                        answer
                            .reasons
                            .iter()
                            .any(|r| matches!(r.kind, ReasonKind::Missing))
                    );
                    let (observed, arm) = (seen.clone(), armed.clone());
                    environment.observe_optional_name_token(move |span, context| {
                        if span == parameter_span && context == target_context {
                            observed.borrow_mut().push((span, context));
                            arm.set(true);
                        }
                    });
                }
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(
            result.nodes.len(),
            parameter_evaluation,
            "停止したparameter評価をcommitせず新nodeを追加しない"
        );
        assert_eq!(&*seen.borrow(), &[(parameter_span, target_context)]);
        assert_eq!(control.stop_reason(), Some(expected));
        assert_eq!(
            Some(probes.get()),
            frozen.get(),
            "停止後はprobeを再開しない"
        );
        let Json::Obj(ref wire) = result.wire() else {
            unreachable!()
        };
        let Json::Arr(answers) = &wire["answers"] else {
            unreachable!()
        };
        assert_eq!(
            &answers[..2],
            &normal_answers[..2],
            "先行確定値と元missing/依存を保持する"
        );
        for index in [2, 3] {
            let answer = &result.answers[index];
            assert_eq!(answer.status, Decision::Undetermined);
            assert!(
                answer.outputs.is_empty(),
                "未完成/未着手を通常値へ昇格しない"
            );
            if !answer
                .reasons
                .iter()
                .any(|r| matches!(&r.kind, ReasonKind::Stop(stop) if stop == &expected))
            {
                problems.push(format!(
                    "{}の元停止理由を失った: {:?}",
                    answer.id, answer.reasons
                ));
            }
        }
        assert!(
            result.answers[2]
                .reasons
                .iter()
                .any(|r| matches!(r.kind, ReasonKind::Missing)
                    && r.missing
                        .iter()
                        .any(|f| f.field.as_deref() == Some("Numeric.Sample.p"))),
            "current引数の元missingを保持する"
        );
        if result.status() != "interrupted" {
            problems.push(format!("status={}", result.status()));
        }
        if result
            .issues
            .iter()
            .any(|r| matches!(r.kind, ReasonKind::Internal(_)))
        {
            problems.push("停止をInternalへ変えた".into());
        }
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let before = probes.get();
        assert_eq!(probes.get(), before);
        assert!(
            problems.is_empty(),
            "同じname_token内既存tickで停止を保持する: {problems:#?}"
        );
    }
    fn data_recheck_example(omitted: &[&str], requests: &[&str]) -> ObservedEvaluation {
        let original = numeric_recheck_fixture(
            &[],
            r#"
 view make(): Packet = Pair(1,2);
 view matched(): Z = match Packet.Pair(7,7) { Pair(left,right) => let copy=right in left+copy; Swap(_,_) => 0; Empty => 0; };
 view inner(x: Packet): Z = match x { Pair(left,right) => left; Swap(_,_) => 0; Empty => 0; };
 view caller(): Z = inner(Pair(7,7))+inner(Pair(7,7));
 view observed(s: Sample): Packet = s.packet;
 view unknown(s: Sample): Z = match s.packet { Pair(left,right) => left; Swap(_,_) => 0; Empty => 0; };
 view nested(): Z = match Envelope.Wrap(Pair(7,7)) { Wrap(Pair(left,_)) => left; _ => 0; };
"#,
        );
        let definitions = std::str::from_utf8(original.definitions()[0].bytes()).unwrap()
            .replace(r#""declarations":["#, r#""declarations":[
{"kind":"data","name":"Numeric.Packet","meaning":"数値の組を区別する。","constructors":[{"name":"Pair","arguments":["Z","Z"],"meaning":"組。"},{"name":"Swap","arguments":["Z","Z"],"meaning":"別の組。"},{"name":"Empty","arguments":[],"meaning":"空。"}]},
{"kind":"data","name":"Numeric.Envelope","meaning":"組を包む。","constructors":[{"name":"Wrap","arguments":[["Data","Numeric.Packet"]],"meaning":"包み。"}]},
{"kind":"data","name":"Numeric.Other","meaning":"異なる型の組。","constructors":[{"name":"Pair","arguments":["Z","Z"],"meaning":"組。"}]},"#)
            .replace(r#""fields":["#, r#""fields":[{"name":"packet","type":["Data","Numeric.Packet"],"meaning":"観測した組。"},"#);
        let checked = archsig_input::definition::check_definitions_controlled(
            &[("definition0", definitions.as_bytes())],
            &quiet(),
        )
        .unwrap();
        let previous = archsig_input::definition::check_definitions_controlled(
            &[("definition0", original.definitions()[0].bytes())],
            &quiet(),
        )
        .unwrap();
        let old_digest = &previous.vocabularies()["Numeric"].digest;
        let new_digest = &checked.vocabularies()["Numeric"].digest;
        let law = std::str::from_utf8(original.law().bytes())
            .unwrap()
            .replace(old_digest, new_digest);
        let mut map = std::str::from_utf8(original.archmap().bytes())
            .unwrap()
            .replace(old_digest, new_digest);
        if !omitted.contains(&"packet") {
            map = map.replace(r#""atoms":["#, r#""atoms":[{"id":"packet","subject":"sample","field":"Numeric.Sample.packet","value":{"tag":"Pair","args":["7","7"]},"origin":"values"},"#);
        }
        evaluate_observed_bytes(
            InputSources::from_bytes(
                vec![definitions.into_bytes()],
                law.into_bytes(),
                map.into_bytes(),
            ),
            requests,
            &quiet(),
        )
        .unwrap()
    }
    fn data_rule_scalar(result: &ObservedEvaluation, source: &str) -> usize {
        result
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                if result.contexts[index].request != 0 || !matches!(node.scalar_payload(), Some(_))
                {
                    return None;
                }
                let span = match &node.rule {
                    Rule::Input {
                        kind: "law",
                        location: Location::Law { span },
                    } => *span,
                    Rule::OrdinaryValue(_) | Rule::BinderValue(_) | Rule::OperandValue(_) => {
                        let source = *node.arguments.first()?;
                        let Some(Payload::Expression {
                            location: Location::Law { span },
                            ..
                        }) = &result.nodes.get(source.0)?.payload
                        else {
                            return None;
                        };
                        if !matches!(result.nodes[source.0].rule, Rule::OrdinarySource(_)) {
                            return None;
                        }
                        *span
                    }
                    _ => return None,
                };
                (result
                    .prepared
                    .inputs()
                    .sources()
                    .law()
                    .bytes()
                    .get(span.0..span.1)
                    == Some(source.as_bytes()))
                .then_some(index)
            })
            .unwrap()
    }
    fn data_scalar_at(result: &ObservedEvaluation, index: usize) -> &Scalar {
        match &result.nodes[index].payload {
            Some(Payload::Scalar(scalar)) => scalar,
            _ => panic!("通常Scalarでない"),
        }
    }
    #[test]
    fn data_constructors_recheck_family_tag_argument_order_and_payload_type_at_prefix() {
        let result = data_recheck_example(&[], &["value=evaluate(Calc.make)"]);
        assert_eq!(result.status(), "complete");
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let value = data_rule_scalar(&result, "Pair(1,2)");
        let prefix = &result.nodes[..=value];
        rebuild_for_origin_and_support_recheck(&result, prefix).unwrap();
        for mutation in 0..4 {
            let mut changed = prefix.to_vec();
            let node = &mut changed[value];
            let Some(Scalar::Data { constructor, args }) = node.scalar_payload_mut() else {
                unreachable!()
            };
            match mutation {
                0 => {
                    *constructor = crate::observed::result::DataConstructor::new(
                        "Numeric.Other",
                        "Numeric.Other.Pair".into(),
                    )
                    .expect("valid Data constructor");
                    node.ty = NodeType::Value(Type::Data(constructor.family().to_owned()));
                }
                1 => {
                    *constructor = crate::observed::result::DataConstructor::new(
                        "Numeric.Packet",
                        "Numeric.Packet.Swap".into(),
                    )
                    .expect("valid Data constructor")
                }
                2 => {
                    args.swap(0, 1);
                    node.arguments.swap(0, 1);
                }
                _ => args[0] = Scalar::Q(1.into(), 1.into()),
            }
            rejects_named_prefix(&result, &changed);
        }
        rebuild_for_origin_and_support_recheck(&result, prefix).unwrap();
    }
    #[test]
    fn data_matches_recheck_selected_arm_binder_path_scope_and_support_at_prefix() {
        let result = data_recheck_example(
            &[],
            &[
                "value=evaluate(Calc.matched)",
                "nested=evaluate(Calc.nested)",
            ],
        );
        assert_eq!(result.status(), "complete");
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let binder = data_rule_scalar(&result, "left");
        let prefix = &result.nodes[..=binder];
        rebuild_for_origin_and_support_recheck(&result, prefix).unwrap();
        let right = data_rule_scalar(&result, "right");
        assert!(right < binder);
        assert_eq!(
            data_scalar_at(&result, binder),
            data_scalar_at(&result, right)
        );
        // 同型同値でも別のconstructor引数位置を読む元名へ付け替えない。
        let mut changed = prefix.to_vec();
        changed[binder].rule = changed[right].rule.clone();
        // rule単独をrightへ変えれば独立した正しいright読取りになるので、
        // 元leftを主張するEvaluationまでのprefixで元使用出現との対応を検査する。
        let evaluation = result.nodes.iter().enumerate().find_map(|(index, node)| {
            matches!(&node.payload, Some(Payload::Evaluation { value: Some(value), .. }) if value.0 == binder).then_some(index)
        }).unwrap();
        changed.extend_from_slice(&result.nodes[changed.len()..=evaluation]);
        rejects_named_prefix(&result, &changed);
        for mutation in 0..2 {
            let mut changed = prefix.to_vec();
            if mutation == 0 {
                changed[binder].scope.readings.insert("Foreign".into());
            } else {
                changed[binder]
                    .support
                    .materialize_mut_for_test()
                    .push(Fact::from(archsig_input::archmap::FactData {
                        snapshot: "v".into(),
                        subject: "sample".into(),
                        field: None,
                        atom: None,
                    }));
            }
            rejects_named_prefix(&result, &changed);
        }
        let root = result.answers[0].outputs["evaluation"].0;
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=root]).unwrap();
        let mut changed = result.nodes[..=root].to_vec();
        let id = *result
            .prepared
            .inputs()
            .law()
            .declarations()
            .get("Calc.matched")
            .map(|d| match &d.signature {
                Signature::View { body, .. } => body,
                _ => unreachable!(),
            })
            .unwrap();
        let ExprKind::Match { arms, .. } = &result.prepared.inputs().law().exprs()[id].kind else {
            unreachable!()
        };
        let selected = match &changed[root].payload {
            Some(Payload::Evaluation { parts, .. }) => parts[0].children[1],
            _ => unreachable!(),
        };
        let source = match &changed[selected.0].payload {
            Some(Payload::Evaluation { expression, .. }) => *expression,
            _ => unreachable!(),
        };
        let wrong_span = result.prepared.inputs().law().exprs()[arms[1].body].span;
        let Some(Payload::Expression { location, .. }) = &mut changed[source.0].payload else {
            unreachable!()
        };
        *location = Location::Law { span: wrong_span };
        changed[source.0].rule = Rule::Input {
            kind: "law",
            location: Location::Law { span: wrong_span },
        };
        rejects_named_prefix(&result, &changed);
    }
    #[test]
    fn unknown_data_match_prefix_keeps_missing_without_tag_binder_or_free_parameter() {
        let result = data_recheck_example(
            &["packet"],
            &[
                "direct=evaluate(Calc.observed,s=@v/sample)",
                "unknown=evaluate(Calc.unknown,s=@v/sample)",
            ],
        );
        assert_eq!(result.status(), "partial");
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let root = result.answers[1].outputs["evaluation"].0;
        let Some(Payload::Evaluation {
            parts,
            value,
            expression,
            ..
        }) = &result.nodes[root].payload
        else {
            unreachable!()
        };
        assert!(value.is_none());
        assert_eq!(parts[0].children.len(), 1);
        assert!(
            result
                .nodes
                .iter()
                .all(|n| !matches!(n.scalar_payload(), Some(Scalar::Data { .. })))
        );
        assert!(result.answers[1].reasons.iter().any(|r| {
            r.missing
                .iter()
                .any(|f| f.field.as_deref() == Some("Numeric.Sample.packet") && f.atom.is_none())
        }));
        let source = expression.0;
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=source]).unwrap();
        let mut changed = result.nodes[..=source].to_vec();
        let Some(Payload::Expression { parameters, .. }) = &mut changed[source].payload else {
            unreachable!()
        };
        parameters.push(("left".into(), Type::Z));
        rejects_named_prefix(&result, &changed);
        let mut changed = result.nodes[..=root].to_vec();
        let Some(Payload::Evaluation { parts, .. }) = &mut changed[root].payload else {
            unreachable!()
        };
        let child = parts[0].children[0];
        parts[0].children.push(child);
        changed[root].arguments.insert(2, child);
        rejects_named_prefix(&result, &changed);
    }
    fn container_recheck_example(omitted: &[&str], requests: &[&str]) -> ObservedEvaluation {
        evaluate_observed_bytes(numeric_recheck_fixture(omitted, r#"
 view ordered(): List<Z> = list<Z>[2,1,2];
 view unique(): Set<Z> = set<Z>{2,1,2};
 view mixed(): (Unit,Text,Bool,List<Z>) = (unit,"kept",false,list<Z>[2,1,2]);
 view absent(): Option<Z> = none<Z>;
 view present(): Option<Z> = some(2);
 view echo(x: List<Z>): List<Z> = x;
 view called(): (List<Z>,List<Z>) = (echo(list<Z>[2,1]),echo(list<Z>[2,1]));
 view unknown(s: Sample): List<Q> = list<Q>[s.q];
 view maybe(s: Sample): Option<Q> = some(s.q);
 view total(s: Sample): Q = sum(list<Q>[s.q]);
 view empty(): (Z,Q,Fp(5),(Z,Q,Fp(5))) = (sum(list<Z>[]),sum(set<Q>{}),sum(list<Fp(5)>[]),sum(list<(Z,Q,Fp(5))>[]));
"#),requests,&quiet()).unwrap()
    }
    #[test]
    fn primitive_containers_recheck_sequence_type_and_option_tags_at_scalar_prefix() {
        let result = container_recheck_example(
            &[],
            &[
                "ordered=evaluate(Calc.ordered)",
                "mixed=evaluate(Calc.mixed)",
                "absent=evaluate(Calc.absent)",
            ],
        );
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let list = data_rule_scalar(&result, "list<Z>[2,1,2]");
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=list]).unwrap();
        let mut changed = result.nodes[..=list].to_vec();
        let Some(Scalar::List { items, .. }) = changed[list].scalar_payload_mut() else {
            unreachable!()
        };
        items.swap(0, 1);
        changed[list].arguments.swap(0, 1);
        rejects_named_prefix(&result, &changed);
        let mut changed = result.nodes[..=list].to_vec();
        let Some(Scalar::List { element, .. }) = changed[list].scalar_payload_mut() else {
            unreachable!()
        };
        *element = Type::Q;
        changed[list].ty = NodeType::Value(Type::List(Box::new(Type::Q)));
        rejects_named_prefix(&result, &changed);
        let mixed = result.answers[1].outputs["value"].0;
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=mixed]).unwrap();
        let mut changed = result.nodes[..=mixed].to_vec();
        let Some(Scalar::Tuple(items)) = changed[mixed].scalar_payload_mut() else {
            unreachable!()
        };
        items.swap(0, 1);
        let ty = Type::Tuple(items.iter().map(Scalar::ty).collect());
        changed[mixed].ty = NodeType::Value(ty);
        changed[mixed].arguments.swap(0, 1);
        rejects_named_prefix(&result, &changed);
        let absent = result.answers[2].outputs["value"].0;
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=absent]).unwrap();
        let mut changed = result.nodes[..=absent].to_vec();
        let Some(Scalar::Option { value, .. }) = changed[absent].scalar_payload_mut() else {
            unreachable!()
        };
        *value = Some(Box::new(Scalar::Z(0.into())));
        rejects_named_prefix(&result, &changed);
    }
    #[test]
    fn primitive_sets_keep_all_source_children_and_accept_extensional_display_order() {
        let result = container_recheck_example(&[], &["value=evaluate(Calc.unique)"]);
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let value = result.answers[0].outputs["value"].0;
        let root = result.answers[0].outputs["evaluation"].0;
        let Scalar::Set { items, .. } = data_scalar_at(&result, value) else {
            unreachable!()
        };
        assert_eq!(items, &vec![Scalar::Z(2.into()), Scalar::Z(1.into())]);
        let Some(Payload::Evaluation { parts, .. }) = &result.nodes[root].payload else {
            unreachable!()
        };
        assert_eq!(parts[0].children.len(), 3);
        assert_eq!(result.nodes[value].arguments.len(), 3);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=value]).unwrap();
        let mut display = result.nodes.clone();
        let Some(Scalar::Set { items, .. }) = display[value].scalar_payload_mut() else {
            unreachable!()
        };
        items.reverse();
        // 同じ集合の独立な表示順は、数学的に不正な導出へ数えない。
        rebuild_for_origin_and_support_recheck(&result, &display[..=value]).unwrap();
        rebuild_for_origin_and_support_recheck(&result, &display).unwrap();
        let mut duplicate = result.nodes[..=value].to_vec();
        let Some(Scalar::Set { items, .. }) = duplicate[value].scalar_payload_mut() else {
            unreachable!()
        };
        items.push(items[0].clone());
        rejects_named_prefix(&result, &duplicate);
        let mut omitted = result.nodes[..=value].to_vec();
        omitted[value].arguments.pop();
        rejects_named_prefix(&result, &omitted);
        let mut reordered = result.nodes[..=value].to_vec();
        reordered[value].arguments.swap(0, 1);
        rejects_named_prefix(&result, &reordered);
    }
    #[test]
    fn primitive_empty_sums_keep_exact_types_and_missing_elements_stay_blocked() {
        let known = container_recheck_example(
            &[],
            &[
                "empty=evaluate(Calc.empty)",
                "absentvalue=evaluate(Calc.absent)",
                "presentvalue=evaluate(Calc.present)",
            ],
        );
        assert_eq!(known.status(), "complete", "{:?}", known.issues);
        rebuild_for_origin_and_support_recheck(&known, &known.nodes).unwrap();
        let zero = Scalar::Tuple(vec![
            Scalar::Z(0.into()),
            Scalar::Q(0.into(), 1.into()),
            Scalar::Fp {
                modulus: "5".into(),
                value: 0.into(),
            },
            Scalar::Tuple(vec![
                Scalar::Z(0.into()),
                Scalar::Q(0.into(), 1.into()),
                Scalar::Fp {
                    modulus: "5".into(),
                    value: 0.into(),
                },
            ]),
        ]);
        assert_eq!(
            data_scalar_at(&known, known.answers[0].outputs["value"].0),
            &zero
        );
        let missing = container_recheck_example(
            &["q"],
            &[
                "unknownlist=evaluate(Calc.unknown,s=@v/sample)",
                "unknownoption=evaluate(Calc.maybe,s=@v/sample)",
                "unknowntotal=evaluate(Calc.total,s=@v/sample)",
            ],
        );
        assert_eq!(missing.status(), "partial", "{:?}", missing.issues);
        rebuild_for_origin_and_support_recheck(&missing, &missing.nodes).unwrap();
        for answer in &missing.answers {
            assert!(!answer.outputs.contains_key("value"));
            assert!(answer.reasons.iter().any(|r| {
                r.missing
                    .iter()
                    .any(|f| f.field.as_deref() == Some("Numeric.Sample.q"))
            }));
        }
        let root = missing.answers[1].outputs["evaluation"].0;
        rebuild_for_origin_and_support_recheck(&missing, &missing.nodes[..=root]).unwrap();
        let mut forged = missing.nodes[..=root].to_vec();
        let Some(Payload::Evaluation { parts, .. }) = &mut forged[root].payload else {
            unreachable!()
        };
        parts[0].children.clear();
        forged[root].arguments.remove(1);
        rejects_named_prefix(&missing, &forged);
    }

    #[test]
    fn primitive_set_and_sum_iterations_preserve_original_stop_inside_actual_evaluation() {
        use archsig_input::result::Signal;
        use std::{
            cell::{Cell, RefCell},
            rc::Rc,
        };
        for operation in ["set", "sum"] {
            let (returns, body) = if operation == "set" {
                ("Set<Z>", "set<Z>{1,2,1}")
            } else {
                ("Z", "sum(list<Z>[1,2,3])")
            };
            let sources = numeric_recheck_fixture(
                &["p"],
                &format!(
                    r#"
 view seed(s: Sample): Q = s.q;
 view missing(s: Sample): Bool = s.p;
 view current(s: Sample): {returns} = {body};
 view later(s: Sample): Q = s.q;
"#
                ),
            );
            let asks = [
                "seed=evaluate(Calc.seed,s=@v/sample)",
                "missing=evaluate(Calc.missing,s=@v/sample)",
                "current=evaluate(Calc.current,s=@v/sample)",
                "later=evaluate(Calc.later,s=@v/sample)",
            ];
            let control = quiet();
            let prepared = prepare_observed(sources.clone(), &asks, &control).unwrap();
            let Signature::View {
                body: expression, ..
            } = &prepared.inputs().law().declarations()["Calc.current"].signature
            else {
                unreachable!()
            };
            let target = prepared.inputs().law().exprs()[*expression].span;
            assert_eq!(&sources.law().bytes()[target.0..target.1], body.as_bytes());
            let context = super::super::call::Context {
                request: 2,
                frame: None,
                iteration: None,
                instance: None,
                case: None,
            };
            let seen = Rc::new(RefCell::new(Vec::new()));
            let progress = seen.clone();
            data::observe_iterations(move |span, actual, name, index| {
                if span == target && actual == context && name == operation {
                    progress.borrow_mut().push(index);
                }
            });
            let normal = evaluate_observed(prepared, &control);
            data::clear_iteration_observer();
            let normal = normal.unwrap();
            assert_eq!(normal.status(), "partial", "{:?}", normal.issues);
            assert_eq!(
                &*seen.borrow(),
                &[0, 1, 2],
                "Source再解析を混ぜず実評価の三要素の進行だけを観測する"
            );
            let graph = rebuild_for_origin_and_support_recheck(&normal, &normal.nodes).unwrap();
            let value = normal.answers[2].outputs["value"];
            if operation == "sum" {
                assert_eq!(graph.scalar(value).unwrap(), &Scalar::Z(6.into()));
            } else {
                assert_eq!(
                    graph.scalar(value).unwrap(),
                    &Scalar::Set {
                        element: Type::Z,
                        items: vec![Scalar::Z(1.into()), Scalar::Z(2.into())]
                    }
                );
            }
            let scalar = value.0;
            rebuild_for_origin_and_support_recheck(&normal, &normal.nodes[..scalar]).unwrap();
            let Json::Obj(ref normal_wire) = normal.wire() else {
                unreachable!()
            };
            let Json::Arr(normal_answers) = &normal_wire["answers"] else {
                unreachable!()
            };
            let expected = Signal::Term;
            let armed = Rc::new(Cell::new(false));
            let probes = Rc::new(Cell::new(0));
            let frozen = Rc::new(Cell::new(None));
            let (arm, count, freeze) = (armed.clone(), probes.clone(), frozen.clone());
            let control = Control::new(move |point| {
                count.set(count.get() + 1);
                if arm.replace(false) {
                    assert_eq!(point, Checkpoint::FiniteIteration);
                    assert!(freeze.replace(Some(count.get())).is_none());
                    Some(Signal::Term)
                } else {
                    None
                }
            });
            let prepared = prepare_observed(sources.clone(), &asks, &control).unwrap();
            let seen = Rc::new(RefCell::new(Vec::new()));
            let observed = seen.clone();
            let result = evaluate_observed_with_validator(
                prepared,
                &control,
                |environment, graph, request, answer| {
                    environment.validate_answer(graph, request, answer)?;
                    if request.id == "missing" {
                        let (observed, armed) = (observed.clone(), armed.clone());
                        data::observe_iterations(move |span, actual, name, index| {
                            if span == target && actual == context && name == operation {
                                observed.borrow_mut().push(index);
                                if index == 1 {
                                    armed.set(true);
                                }
                            }
                        });
                    }
                    Ok(())
                },
            );
            data::clear_iteration_observer();
            let result = result.unwrap();
            assert_eq!(
                &*seen.borrow(),
                &[0, 1],
                "実評価loopの第一要素完了後、第二要素の既存tickで停止する"
            );
            assert_eq!(
                result.nodes.len(),
                scalar,
                "未完成のcontainer/sum値をcommitしない"
            );
            assert_eq!(control.stop_reason(), Some(expected));
            assert_eq!(result.status(), "interrupted", "{:?}", result.issues);
            assert!(
                result
                    .issues
                    .iter()
                    .all(|r| !matches!(r.kind, ReasonKind::Internal(_)))
            );
            let Json::Obj(ref wire) = result.wire() else {
                unreachable!()
            };
            let Json::Arr(answers) = &wire["answers"] else {
                unreachable!()
            };
            assert_eq!(
                &answers[..2],
                &normal_answers[..2],
                "先行値と元missingを保持する"
            );
            for answer in &result.answers[2..] {
                assert_eq!(answer.status, Decision::Undetermined);
                assert!(answer.outputs.is_empty());
                assert!(
                    answer
                        .reasons
                        .iter()
                        .any(|r| matches!(&r.kind,ReasonKind::Stop(actual) if actual==&expected))
                );
            }
            rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
            let before = probes.get();
            assert_eq!(probes.get(), before);
        }
    }
    include!("ordinary_comprehension_tests.rs");
    fn comprehension_recheck_example(requests: &[&str]) -> ObservedEvaluation {
        evaluate_observed_bytes(
            numeric_recheck_fixture(
                &[],
                r#"
 view list_case(): Set<Z> = let older=list<Z>[2,1,2] in set { x+1 | x in list<Z>[2,1,2] where x>1 };
 view set_case(): Set<Z> = set { x+1 | x in set<Z>{2,1} };
 view repeated(): (Set<Z>,Set<Z>) = (list_case(),list_case());
"#,
            ),
            requests,
            &quiet(),
        )
        .unwrap()
    }
    fn iteration_binder_scalar(result: &ObservedEvaluation) -> usize {
        result.nodes.iter().enumerate().find_map(|(index,node)| {
            (result.contexts[index].iteration==Some(0) && matches!(node.scalar_payload(),Some(_)) && matches!(&node.rule,Rule::Input {kind:"law",location:Location::Law {span}} | Rule::BinderValue(Location::Law {span}) if result.prepared.inputs().sources().law().bytes().get(span.0..span.1)==Some(b"x"))).then_some(index)
        }).unwrap()
    }
    #[test]
    fn set_comprehension_prefix_rechecks_domain_list_position_binder_type_and_value() {
        let mut result = comprehension_recheck_example(&["value=evaluate(Calc.list_case)"]);
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let binder = iteration_binder_scalar(&result);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=binder]).unwrap();
        let original = result.iterations[0].clone();
        result.iterations[0].member = super::super::call::Member::ListPosition(1);
        rejects_named_prefix(&result, &result.nodes[..=binder]);
        result.iterations[0] = original.clone();
        for mutation in 0..2 {
            let mut changed = result.nodes[..=binder].to_vec();
            if mutation == 0 {
                changed[binder].payload = Some(Payload::scalar(Scalar::Z(1.into())));
            } else {
                changed[binder].payload = Some(Payload::scalar(Scalar::Q(2.into(), 1.into())));
                changed[binder].ty = NodeType::Value(Type::Q);
            }
            rejects_named_prefix(&result, &changed);
        }
        let earlier=result.nodes.iter().enumerate().find_map(|(index,node)| {
            (index<original.domain.0 && matches!(&node.payload,Some(Payload::Evaluation {value:Some(value),..}) if matches!(result.nodes[value.0].scalar_payload(),Some(Scalar::List {..})))).then_some(NodeRef(index))
        }).unwrap();
        assert_ne!(earlier, original.domain);
        assert_eq!(
            data_scalar_at(
                &result,
                match &result.nodes[earlier.0].payload {
                    Some(Payload::Evaluation {
                        value: Some(value), ..
                    }) => value.0,
                    _ => unreachable!(),
                }
            ),
            data_scalar_at(
                &result,
                match &result.nodes[original.domain.0].payload {
                    Some(Payload::Evaluation {
                        value: Some(value), ..
                    }) => value.0,
                    _ => unreachable!(),
                }
            )
        );
        result.iterations[0].domain = earlier;
        let mut changed = result.nodes[..=binder].to_vec();
        for (index, node) in changed.iter_mut().enumerate() {
            if result.contexts[index].iteration == Some(0) {
                for reference in &mut node.arguments {
                    if *reference == original.domain {
                        *reference = earlier;
                    }
                }
            }
        }
        rejects_named_prefix(&result, &changed);
        result.iterations[0] = original;
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
    }
    #[test]
    fn set_comprehension_set_members_are_extensional_and_prefix_support_is_original() {
        let mut result = comprehension_recheck_example(&["value=evaluate(Calc.set_case)"]);
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let domain = result.iterations[0].domain;
        let domain_value = match &result.nodes[domain.0].payload {
            Some(Payload::Evaluation {
                value: Some(value), ..
            }) => *value,
            _ => unreachable!(),
        };
        let mut display = result.nodes.clone();
        let Some(Scalar::Set { items, .. }) = display[domain_value.0].scalar_payload_mut() else {
            unreachable!()
        };
        items.reverse();
        let output = result.answers[0].outputs["value"].0;
        let Some(Scalar::Set { items, .. }) = display[output].scalar_payload_mut() else {
            unreachable!()
        };
        items.reverse();
        rebuild_for_origin_and_support_recheck(&result, &display[..=output]).unwrap();
        rebuild_for_origin_and_support_recheck(&result, &display).unwrap();
        let binder = iteration_binder_scalar(&result);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=binder]).unwrap();
        let original = result.iterations[0].member.clone();
        result.iterations[0].member = super::super::call::Member::SetElement(Scalar::Z(9.into()));
        rejects_named_prefix(&result, &result.nodes[..=binder]);
        result.iterations[0].member = original;
        for mutation in 0..3 {
            let mut changed = result.nodes[..=binder].to_vec();
            let source=match &changed[binder].rule {Rule::Input {location:Location::Law {span},..}|Rule::BinderValue(Location::Law{span})=>result.nodes.iter().enumerate().find_map(|(index,node)| (index<binder&&result.contexts[index].iteration==Some(0)&&matches!(&node.payload,Some(Payload::Expression {location:Location::Law {span:actual},..}) if actual==span)).then_some(index)).unwrap(),_=>unreachable!()};
            match mutation {
                0 => {
                    changed[source].scope.readings.insert("Foreign".into());
                }
                1 => {
                    changed[binder]
                        .support
                        .materialize_mut_for_test()
                        .push(Fact::from(archsig_input::archmap::FactData {
                            snapshot: "v".into(),
                            subject: "sample".into(),
                            field: None,
                            atom: None,
                        }));
                }
                _ => {
                    changed[source].arguments.pop();
                }
            }
            rejects_named_prefix(&result, &changed);
        }
    }
    #[test]
    fn list_projection_rechecks_order_and_accepts_permuted_set_inputs() {
        let result = evaluate_observed_bytes(
            numeric_recheck_fixture(
                &[],
                "view ordered(): List<Z> = list { x | x in set<Z>{2,1} };",
            ),
            &["value=evaluate(Calc.ordered)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        let output = result.answers[0].outputs["value"].0;
        let domain = result.iterations[0].domain;
        let Some(Payload::Evaluation {
            value: Some(domain_value),
            ..
        }) = &result.nodes[domain.0].payload
        else {
            panic!("元のSetを評価した証拠")
        };
        let mut nodes = result.nodes.clone();
        let Some(Scalar::Set { items, .. }) = nodes[domain_value.0].scalar_payload_mut() else {
            panic!("元のSet")
        };
        items.reverse();
        rebuild_for_origin_and_support_recheck(&result, &nodes).unwrap();
        let Some(Scalar::List { items, .. }) = nodes[output].scalar_payload_mut() else {
            panic!("順序付きの射影")
        };
        assert_eq!(items, &[Scalar::Z(1.into()), Scalar::Z(2.into())]);
        items.reverse();
        rejects_named_prefix(&result, &nodes);
    }
    #[test]
    fn set_comprehension_empty_domain_does_not_implement_map_container_results() {
        let body = "set { list<Map<Sample,Sample>>[] | x in list<Z>[] }";
        let sources = numeric_recheck_fixture(
            &[],
            &format!(
                "view normal(): Set<Z> = set {{ x+1 | x in list<Z>[1] }}; view deferred(): Set<List<Map<Sample,Sample>>> = {body};"
            ),
        );
        let normal =
            evaluate_observed_bytes(sources.clone(), &["value=evaluate(Calc.normal)"], &quiet())
                .unwrap();
        assert_eq!(normal.status(), "complete");
        // Keep the original regression test identity; known Map container values are now supported.
        let result = evaluate_observed_bytes(
            sources.clone(),
            &["value=evaluate(Calc.deferred)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(result.status(), "complete");
        let answer = &result.answers[0];
        assert_eq!(answer.status, Decision::Established);
        let Some(Scalar::Set { element, items }) =
            result.nodes[answer.outputs["value"].0].scalar_payload()
        else {
            panic!("typed empty Set")
        };
        assert!(items.is_empty());
        let sample = Type::Ref("Numeric.Sample".into());
        assert_eq!(
            *element,
            Type::List(Box::new(Type::Map(
                Box::new(sample.clone()),
                Box::new(sample)
            )))
        );
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
    }
    #[test]
    fn set_comprehension_captures_enclosing_let_rhs_without_reassigning_its_origin() {
        let result = evaluate_observed_bytes(
            numeric_recheck_fixture(
                &[],
                "view capture(): Set<Z> = let y=10 in set { x+y | x in list<Z>[1,2] };",
            ),
            &["value=evaluate(Calc.capture)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        let value = result.answers[0].outputs["value"];
        assert_eq!(
            data_scalar_at(&result, value.0),
            &Scalar::Set {
                element: Type::Z,
                items: vec![Scalar::Z(11.into()), Scalar::Z(12.into())]
            }
        );
        assert_eq!(
            result.nodes[value.0].ty,
            NodeType::Value(Type::Set(Box::new(Type::Z)))
        );
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let rhs = data_rule_scalar(&result, "10");
        assert_eq!(result.contexts[rhs].iteration, None);
        let rhs_evaluation = result.nodes.iter().enumerate().find_map(|(index, node)| matches!(&node.payload, Some(Payload::Evaluation { value: Some(value), .. }) if value.0 == rhs).then_some(NodeRef(index))).unwrap();
        assert_eq!(result.contexts[rhs_evaluation.0].iteration, None);
        let bytes = result.prepared.inputs().sources().law().bytes();
        let mut captured = false;
        let mut scalar_prefix = false;
        for (index, node) in result.nodes.iter().enumerate() {
            if let Some(Payload::Evaluation {
                expression, parts, ..
            }) = &node.payload
                && let Some(Payload::Expression {
                    location: Location::Law { span },
                    ..
                }) = &result.nodes[expression.0].payload
                && bytes.get(span.0..span.1) == Some(b"y")
            {
                captured = true;
                assert!(result.contexts[index].iteration.is_some());
                assert_eq!(
                    parts[0].children,
                    vec![rhs_evaluation],
                    "外側letの元RHS Evaluationを参照し、反復内へ再所属させない"
                );
            }
            if matches!(node.scalar_payload(), Some(_))
                && matches!(&node.rule, Rule::Input { kind: "law", location: Location::Law { span } } if bytes.get(span.0..span.1) == Some(b"x+y"))
            {
                rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=index]).unwrap();
                scalar_prefix = true;
            }
        }
        assert!(captured && scalar_prefix);
    }
    #[test]
    fn set_comprehension_nested_let_and_outer_pattern_captures_keep_original_producers() {
        let result = evaluate_observed_bytes(
            numeric_recheck_fixture(
                &["p"],
                r#"
 view nested_capture(): Set<Set<Z>> = set { let y=x+10 in set { y+z | z in list<Z>[1,2] } | x in list<Z>[1,2] };
 view pattern_capture(s: Sample): Set<Z> = match 10 { held => set { held+x | x in if s.p then list<Z>[1,2] else list<Z>[1,2] }; };
"#,
            ),
            &[
                "nested=evaluate(Calc.nested_capture)",
                "pattern=evaluate(Calc.pattern_capture,s=@v/sample)",
            ],
            &quiet(),
        )
        .unwrap();
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        let set = |items: &[i32]| Scalar::Set {
            element: Type::Z,
            items: items.iter().map(|n| Scalar::Z((*n).into())).collect(),
        };
        assert_eq!(
            data_scalar_at(&result, result.answers[0].outputs["value"].0),
            &Scalar::Set {
                element: Type::Set(Box::new(Type::Z)),
                items: vec![set(&[12, 13]), set(&[13, 14])],
            }
        );
        assert_eq!(
            data_scalar_at(&result, result.answers[1].outputs["value"].0),
            &set(&[11, 12])
        );
        assert!(result.answers[1].scope.completions);
        assert!(result.answers[1].reasons.iter().any(|reason| {
            reason
                .missing
                .iter()
                .any(|fact| fact.field.as_deref() == Some("Numeric.Sample.p"))
        }));
        let evaluation = &result.nodes[result.answers[1].outputs["evaluation"].0];
        assert!(!matches!(
            &result.nodes[evaluation.arguments[0].0].payload,
            Some(Payload::CompletionSeed { .. })
        ));
        assert!(!result.cases.iter().any(|case| case.caller.request == 1));
        let Some(Payload::Evaluation {
            value: Some(value), ..
        }) = &evaluation.payload
        else {
            panic!("checked original pattern result");
        };
        assert_eq!(data_scalar_at(&result, value.0), &set(&[11, 12]));
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
    }
    fn plain_ref_fixture() -> InputSources {
        let definitions = r#"{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0","vocabularies":[{"semantics":"archsig/0.6.0","namespace":"Roster","version":"1","dependencies":[],"declarations":[
{"kind":"entity","name":"Roster.Root","meaning":"所属先。","parameters":[],"fields":[],"alignments":[]},
{"kind":"entity","name":"Roster.E","meaning":"登録対象。","parameters":[{"name":"owner","type":["Ref","Roster.Root"],"meaning":"所属先。"}],"fields":[{"name":"flag","type":"Bool","meaning":"条件。"}],"alignments":[]},
{"kind":"entity","name":"Roster.Other","meaning":"異なる型。","parameters":[],"fields":[],"alignments":[]},
{"kind":"entity","name":"Roster.Empty","meaning":"空の登録族。","parameters":[],"fields":[],"alignments":[]},
{"kind":"data","name":"Roster.At","meaning":"登録対象を含む値。","constructors":[{"name":"NoneCase","arguments":[],"meaning":"参照なし。"},{"name":"At","arguments":[["Ref","Roster.E"]],"meaning":"参照あり。"}]}]}]}"#;
        let checked = archsig_input::definition::check_definitions(&[(
            "definition0",
            definitions.as_bytes(),
        )])
        .unwrap();
        let digest = &checked.vocabularies()["Roster"].digest;
        let law = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Calc {{
 use vocabulary Roster version "1" digest "{digest}";
 view all(): Bool = forall r:E . r=r;
 view powers(): Bool = forall item:Set<E> . item=item;
 view voidproduct(): Bool = forall item:(Empty,E) . true;
 view negative(): Bool = forall r:E . r.flag;
 law required called(): negative();
 law required both(): negative() and negative();
 view observe(s:E): Bool = s.flag;
 view full(): Bool = forall r:E . true;
 view construct(): Bool = forall item:(E,Bool) . true;
 view later(): Z = 9;
}}
"#
        );
        let map = format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[{{"namespace":"Roster","version":"1","digest":"{digest}"}}],
"sources":[{{"id":"scan","uri":"urn:fixture:plain-ref-roster","revision":"r1","digest":"sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}}],
"origins":[{{"id":"ov","mode":"specification","method":"最初の登録表。","locations":[{{"source":"scan","path":"v.model","span":[0,1]}}]}},{{"id":"ow","mode":"proposed","method":"次の登録表。","locations":[{{"source":"scan","path":"w.model","span":[2,3]}}]}},{{"id":"oz","mode":"observed","method":"空の登録表。","locations":[{{"source":"scan","path":"z.model","span":[4,5]}}]}}],
"snapshots":[{{"id":"v","origin":"ov","subjects":[{{"id":"root","type":"Roster.Root","origin":"ov"}},{{"id":"item","type":"Roster.E","origin":"ov"}},{{"id":"other","type":"Roster.Other","origin":"ov"}}],"atoms":[]}},
{{"id":"w","origin":"ow","subjects":[{{"id":"root","type":"Roster.Root","origin":"ow"}},{{"id":"item","type":"Roster.E","origin":"ow"}}],"atoms":[{{"id":"flag","subject":"item","field":"Roster.E.flag","value":false,"origin":"ow"}}]}},
{{"id":"z","origin":"oz","subjects":[],"atoms":[]}}]}}"#
        );
        InputSources::from_bytes(
            vec![definitions.as_bytes().to_vec()],
            law.into_bytes(),
            map.into_bytes(),
        )
    }
    fn plain_ref_example(asks: &[&str]) -> ObservedEvaluation {
        evaluate_observed_bytes(plain_ref_fixture(), asks, &quiet()).unwrap()
    }
    #[test]
    fn plain_ref_owned_type_syntax_stays_distinct_from_plain_roster() {
        let sources = plain_ref_fixture();
        let law = String::from_utf8(sources.law().bytes().to_vec())
            .unwrap()
            .replace(
                " view later(): Z = 9;",
                r#" view later(): Z = 9;
 view plain(root:Root): Bool = forall r:E . true;
 view owned(root:Root): Bool = forall r:E[root] . true;
 view nested_owned(root:Root): Bool = exists packed:(Unit,Option<Set<E[root]>>) . false;
"#,
            );
        let sources = InputSources::from_bytes(
            sources
                .definitions()
                .iter()
                .map(|d| d.bytes().to_vec())
                .collect(),
            law.as_bytes().to_vec(),
            sources.archmap().bytes().to_vec(),
        );
        let normal = evaluate_observed_bytes(
            sources.clone(),
            &["normal=evaluate(Calc.plain,root=@v/root)"],
            &quiet(),
        )
        .unwrap();
        assert_eq!(normal.status(), "complete", "{:?}", normal.issues);
        assert_eq!(
            data_scalar_at(&normal, normal.answers[0].outputs["value"].0),
            &Scalar::Bool(true)
        );
        let domain = in_domain(&normal, 0);
        assert!(
            matches!(&normal.nodes[domain].payload,Some(Payload::Domain {elements,..}) if elements.len()==2)
        );
        rebuild_for_origin_and_support_recheck(&normal, &normal.nodes[..=domain]).unwrap();
        rebuild_for_origin_and_support_recheck(
            &normal,
            &normal.nodes[..=normal.answers[0].outputs["value"].0],
        )
        .unwrap();
        for (name, original) in [
            ("owned", "forall r:E[root] . true"),
            (
                "nested_owned",
                "exists packed:(Unit,Option<Set<E[root]>>) . false",
            ),
        ] {
            let ask = format!("bad=evaluate(Calc.{name},root=@v/root)");
            let result = evaluate_observed_bytes(sources.clone(), &[&ask], &quiet()).unwrap();
            owned_type_private_completed_missing(&result, &law, original);
        }
    }
    #[test]
    fn plain_ref_exhaustion_rechecks_complete_coverage_and_accepts_set_presentations() {
        let result = plain_ref_example(&[
            "all=evaluate(Calc.all)",
            "sets=evaluate(Calc.powers)",
            "empty=evaluate(Calc.voidproduct)",
        ]);
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let proof = result
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                (result.contexts[index].request == 0
                    && matches!(&node.payload, Some(Payload::FiniteExhaustion { .. })))
                .then_some(index)
            })
            .unwrap();
        let Some(Payload::FiniteExhaustion { instances, .. }) = &result.nodes[proof].payload else {
            unreachable!()
        };
        let bodies = instances.clone();
        assert_eq!(bodies.len(), 2);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=proof]).unwrap();
        for mutation in 0..6 {
            let mut changed = result.nodes[..=proof].to_vec();
            match mutation {
                0 => {
                    let Some(Payload::FiniteExhaustion { checked, .. }) =
                        &mut changed[proof].payload
                    else {
                        unreachable!()
                    };
                    *checked = 1;
                }
                1 => {
                    finite_instances(&mut changed, proof, vec![bodies[0]]);
                    let Some(Payload::FiniteExhaustion { checked, .. }) =
                        &mut changed[proof].payload
                    else {
                        unreachable!()
                    };
                    *checked = 1;
                }
                2 => finite_instances(&mut changed, proof, vec![bodies[0], bodies[0]]),
                3 => {
                    changed[proof].scope.quantifiers[0].kind =
                        archsig_input::law::ast::QuantKind::Exists
                }
                4 => {
                    changed[proof].scope.modes.remove("observed");
                }
                _ => {
                    changed[proof].support.materialize_mut_for_test().clear();
                }
            }
            rejects_named_prefix(&result, &changed);
        }
        let Some(Payload::Evaluation {
            value: Some(value), ..
        }) = &result.nodes[bodies[0].0].payload
        else {
            unreachable!()
        };
        let value = value.0;
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=value]).unwrap();
        let mut changed = result.nodes[..=value].to_vec();
        changed[value].payload = Some(Payload::scalar(Scalar::Bool(false)));
        rejects_named_prefix(&result, &changed);
        let value = result.answers[0].outputs["value"].0;
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=value]).unwrap();
        let mut changed = result.nodes[..=value].to_vec();
        changed[value].evidence.clear();
        rejects_named_prefix(&result, &changed);
        let mut reordered = result.nodes.clone();
        let mut reverse = bodies;
        reverse.reverse();
        finite_instances(&mut reordered, proof, reverse);
        rebuild_for_origin_and_support_recheck(&result, &reordered).unwrap();
        let domain = in_domain(&result, 0);
        let mut reordered = result.nodes.clone();
        let Some(Payload::Domain { elements, .. }) = &mut reordered[domain].payload else {
            unreachable!()
        };
        elements.reverse();
        let refs = elements.clone();
        reordered[domain].arguments.truncate(1);
        reordered[domain].arguments.extend(refs);
        rebuild_for_origin_and_support_recheck(&result, &reordered).unwrap();
        let set=result.nodes.iter().enumerate().find_map(|(index,node)|(result.contexts[index].request==1 && matches!(node.scalar_payload(),Some(Scalar::Set {items,..}) if items.len()==2)).then_some(index)).unwrap();
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=set]).unwrap();
        let mut reordered = result.nodes.clone();
        let Some(Scalar::Set { items, .. }) = reordered[set].scalar_payload_mut() else {
            unreachable!()
        };
        items.reverse();
        rebuild_for_origin_and_support_recheck(&result, &reordered).unwrap();
    }
    fn type_quantifier_fixture() -> InputSources {
        numeric_recheck_fixture(
            &[],
            r#"
 view all(): Bool = forall bit: Bool . bit=bit;
 view unused(): Bool = forall item: Option<Bool> . true;
 view powers(): Bool = forall bag: Set<Bool> . count(bag)<=2;
 view negative(s: Sample): Bool = forall bit: Bool . bit or s.p;
 law required called(x: Sample): negative(x);
 law required both(x: Sample): negative(x) and negative(x);
 view nested(): Bool = let flag=true in forall singleton: Unit . exists bit in list<Bool>[flag] . match bit { held => exists option: Option<Bool> . held and option=option; };
 view observe(s: Sample): Q = s.q;
 view full(): Bool = forall bit: Bool . true;
 view early(): Bool = forall bit: Bool . bit;
 view later(): Z = 9;
"#,
        )
    }
    fn type_quantifier_example(requests: &[&str]) -> ObservedEvaluation {
        evaluate_observed_bytes(type_quantifier_fixture(), requests, &quiet()).unwrap()
    }
    #[test]
    fn type_quantifier_exhaustion_rechecks_coverage_binder_body_and_evidence() {
        let mut result = type_quantifier_example(&[
            "full=evaluate(Calc.all)",
            "powers=evaluate(Calc.powers)",
            "nested=evaluate(Calc.nested)",
        ]);
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        let proof = result
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                (result.contexts[index].request == 0
                    && matches!(&node.payload, Some(Payload::FiniteExhaustion { .. })))
                .then_some(index)
            })
            .unwrap();
        let Some(Payload::FiniteExhaustion { instances, .. }) = &result.nodes[proof].payload else {
            unreachable!()
        };
        let bodies = instances.clone();
        assert_eq!(bodies.len(), 2);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=proof]).unwrap();
        for mutation in 0..4 {
            let mut changed = result.nodes[..=proof].to_vec();
            match mutation {
                0 => {
                    if let Some(Payload::FiniteExhaustion { checked, .. }) =
                        &mut changed[proof].payload
                    {
                        *checked = 1;
                    }
                }
                1 => finite_instances(&mut changed, proof, vec![bodies[0]]),
                2 => finite_instances(&mut changed, proof, vec![bodies[0], bodies[0]]),
                _ => {
                    changed[proof].scope.quantifiers[0].kind =
                        archsig_input::law::ast::QuantKind::Exists
                }
            }
            rejects_named_prefix(&result, &changed);
        }
        let binder = iteration_binder_scalar_for_name(&result);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=binder]).unwrap();
        let old = result.iterations[0].member.clone();
        result.iterations[0].member = super::super::call::Member::SetElement(Scalar::Bool(true));
        rejects_named_prefix(&result, &result.nodes[..=binder]);
        result.iterations[0].member = old;
        let Some(Payload::Evaluation {
            value: Some(body_value),
            ..
        }) = &result.nodes[bodies[0].0].payload
        else {
            unreachable!()
        };
        let body_value = body_value.0;
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=body_value]).unwrap();
        let mut changed = result.nodes[..=body_value].to_vec();
        changed[body_value].payload = Some(Payload::scalar(Scalar::Bool(false)));
        rejects_named_prefix(&result, &changed);
        let scalar = result.answers[0].outputs["value"].0;
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=scalar]).unwrap();
        let mut changed = result.nodes[..=scalar].to_vec();
        changed[scalar].evidence.clear();
        rejects_named_prefix(&result, &changed);
        let mut reordered = result.nodes.clone();
        let mut reverse = bodies;
        reverse.reverse();
        finite_instances(&mut reordered, proof, reverse);
        rebuild_for_origin_and_support_recheck(&result, &reordered).unwrap();
        let domain = in_domain(&result, 1);
        let mut reordered = result.nodes.clone();
        let Some(Payload::Domain { elements, .. }) = &mut reordered[domain].payload else {
            unreachable!()
        };
        elements.reverse();
        let reverse = elements.clone();
        reordered[domain].arguments.truncate(1);
        reordered[domain].arguments.extend(reverse);
        rebuild_for_origin_and_support_recheck(&result, &reordered).unwrap();
        let set=result.nodes.iter().enumerate().find_map(|(index,node)|(result.contexts[index].request==1 && matches!(node.scalar_payload(),Some(Scalar::Set {items,..}) if items.len()==2)).then_some(index)).unwrap();
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=set]).unwrap();
        let mut reordered = result.nodes.clone();
        let Some(Scalar::Set { items, .. }) = reordered[set].scalar_payload_mut() else {
            unreachable!()
        };
        items.reverse();
        rebuild_for_origin_and_support_recheck(&result, &reordered).unwrap();
    }
    fn with_delivery_quantifier(
        name: &str,
        control: &Control,
        run: impl FnOnce(&mut Evaluator<'_, '_>, ExprId),
    ) {
        let operation = if name.starts_with("root_") {
            "check"
        } else {
            "evaluate"
        };
        let text = format!("value={operation}(Calc.{name})");
        with_delivery_request(in_quantifier_fixture(), &text, control, run);
    }
    fn with_delivery_request(
        sources: InputSources,
        text: &str,
        control: &Control,
        run: impl FnOnce(&mut Evaluator<'_, '_>, ExprId),
    ) {
        let prepared = prepare_observed(sources, &[text], control).unwrap();
        let environment = Environment::with_prepared(&prepared, control).unwrap();
        let request = &prepared.requests().requests()[0];
        let declaration = &prepared.inputs().law().declarations()[request.declaration().unwrap()];
        let (params, body) = match &declaration.signature {
            Signature::View { params, body, .. } | Signature::Law { params, body, .. } => {
                (params, body)
            }
            _ => unreachable!(),
        };
        let mut graph = Graph::new(control);
        graph.requests = prepared.requests().requests().to_vec().into();
        let mut evaluator = Evaluator {
            environment: &environment,
            graph: &mut graph,
            control,
            request,
            declaration,
            bindings: vec![],
            lexical: BTreeMap::new(),
            formal: BTreeMap::new(),
            base: Scope::default(),
            retained_scope: Scope::default(),
            reasons: vec![],
            completed: BTreeMap::new(),
            answer_evaluation: None,
            verified_observed: None,
            completing: false,
            finite_universal: None,
            sources: BTreeMap::new(),
        };
        let _architecture = environment.enter_architecture(evaluator.graph).unwrap();
        evaluator.base.readings.insert(declaration.reading.clone());
        evaluator.bind(params).unwrap();
        evaluator.prepare_source(*body).unwrap();
        run(&mut evaluator, *body);
    }
    #[test]
    fn delivery_close_support_keeps_fact_recipe_after_graph_values_are_released() {
        let law = include_str!("../../../../tests/fixtures/counter.law").replace(
            "  view amount(s: State): Z = s.count;",
            "  view amount(s: State): Z = s.count;\n view supported(s:State):Bool=forall n in list<Z>[1,2] . s.count>=n;",
        );
        let sources = InputSources::from_bytes(
            vec![include_bytes!("../../../../tests/fixtures/counter.atoms.json").to_vec()],
            law.into_bytes(),
            include_bytes!("../../../../tests/fixtures/counter.archmap.json").to_vec(),
        );
        let control = quiet();
        with_delivery_request(
            sources,
            "value=evaluate(CountCheck.supported,bind.s=@v/s)",
            &control,
            |evaluator, body| {
                let prefix = evaluator.graph.suffix_checkpoint();
                let evaluated = evaluator.eval(body).unwrap();
                let Some(Payload::Scalar(value)) = &evaluator
                    .graph
                    .get(evaluated.value().unwrap())
                    .unwrap()
                    .payload
                else {
                    panic!("actual Bool value");
                };
                let released = std::sync::Arc::downgrade(value);
                let expected = evaluated.support.materialize(&control).unwrap();
                assert!(
                    !expected.is_empty(),
                    "fixture reads the actual subject and count slot"
                );
                let mut ownership = delivery::RegionOwnership::new(&prefix);
                let closed = ownership
                    .close_body(evaluator.environment, evaluator.graph, &evaluated, &[])
                    .unwrap();
                assert!(
                    closed.support.same_recipe(&evaluated.support),
                    "closing Graph-free support must retain its shared recipe"
                );
                drop(evaluated);
                evaluator.completed.clear();
                evaluator.sources.clear();
                evaluator.graph.discard_suffix(&prefix).unwrap();
                assert!(
                    released.upgrade().is_none(),
                    "Fact support must not retain the body value"
                );
                assert_eq!(closed.truth, Some(true));
                assert_eq!(closed.support.materialize(&control).unwrap(), expected);
            },
        );
    }
    #[test]
    fn delivery_root_shared_loop_drops_completed_bodies_and_keeps_domain() {
        for (name, expected, counters) in [
            ("full", Some(true), 0),
            ("early", Some(false), 1),
            ("empty", Some(false), 0),
        ] {
            let control = quiet();
            with_delivery_quantifier(name, &control, |evaluator, body| {
                let mut fold = delivery::RootProgress::default();
                let result = evaluator
                    .quantification_closed(body, &mut fold)
                    .unwrap_or_else(|failure| panic!("{name}: {failure:?}"));
                assert_eq!(result.truth, expected, "{name}");
                assert_eq!(result.counterexamples.len(), counters, "{name}");
                assert!(evaluator.graph.iterations.is_empty(), "{name}");
                assert!(
                    !evaluator.graph.nodes.iter().any(|node| matches!(
                        node.payload,
                        Some(Payload::Counterexample { .. } | Payload::FiniteExhaustion { .. })
                    )),
                    "{name}"
                );
                assert!(
                    evaluator
                        .graph
                        .nodes
                        .iter()
                        .any(|node| node.ty == NodeType::Domain),
                    "{name}"
                );
                assert!(
                    result.scope.quantifiers.iter().any(|q| q.domain.is_some()),
                    "{name}"
                );
            });
        }
    }
    #[test]
    fn delivery_root_stop_keeps_only_current_recorded_tail_and_closed_prefix() {
        use std::{cell::Cell, rc::Rc};
        let armed = Rc::new(Cell::new(false));
        let polls = Rc::new(Cell::new(0));
        let (trigger, counted) = (armed.clone(), polls.clone());
        let control = Control::new(move |_| {
            counted.set(counted.get() + 1);
            trigger.get().then_some(Signal::Term)
        });
        with_delivery_quantifier("early", &control, |evaluator, body| {
            let closed = Rc::new(Cell::new(false));
            let (seen, trigger) = (closed.clone(), armed.clone());
            data::observe_iterations(move |_, context, phase, _| {
                if phase == "delivery_body_closed" {
                    seen.set(true);
                }
                if seen.get() && context.iteration.is_some() && phase == "ordinary_source" {
                    trigger.set(true);
                }
            });
            let mut fold = delivery::RootProgress::default();
            let result = evaluator.quantification_closed(body, &mut fold);
            data::clear_iteration_observer();
            assert!(matches!(result, Err(Failure::Stop(Signal::Term))));
            assert!(closed.get());
            let frozen = polls.get();
            assert_eq!(fold.completed_len(), 1);
            assert_eq!(evaluator.graph.iterations.len(), 1);
            assert!(!evaluator.retained_scope.quantifiers.is_empty());
            // Prefix counterexample is owned by fold; the unfinished body's
            // committed Source stays recorded. Inspection does not reenter Control.
            assert!(
                !evaluator
                    .graph
                    .nodes
                    .iter()
                    .any(|node| matches!(node.payload, Some(Payload::Counterexample { .. })))
            );
            assert_eq!(polls.get(), frozen);
        });
    }
    #[test]
    fn delivery_root_seal_preserves_body_and_final_root_counterexample_order() {
        let control = quiet();
        with_delivery_quantifier("root_early", &control, |evaluator, body| {
            assert!(evaluator.closed_root_eligible(body, None).unwrap());
            let mut progress = delivery::RootProgress::default();
            let answer = evaluator
                .closed_root_answer(&[], body, &mut progress)
                .unwrap();
            assert_eq!(answer.status, Decision::Refuted);
            assert_eq!(answer.counterexamples.len(), 2);
            assert_eq!(answer.counterexamples[0].bindings.len(), 1);
            assert!(answer.counterexamples[1].bindings.is_empty());
            for counterexample in &answer.counterexamples {
                assert_eq!(*counterexample.left.scalar, Scalar::Bool(false));
                assert_eq!(*counterexample.right.scalar, Scalar::Bool(true));
            }
            assert_ne!(
                answer.counterexamples[0].left.producer,
                answer.counterexamples[1].left.producer
            );
            assert!(progress.closed_body.is_none());
            assert!(evaluator.graph.iterations.is_empty());
        });
    }
    #[test]
    fn delivery_root_sealing_stop_keeps_completed_typed_body() {
        use std::{cell::Cell, rc::Rc};
        let armed = Rc::new(Cell::new(false));
        let trigger = armed.clone();
        let control = Control::new(move |_| trigger.get().then_some(Signal::Int));
        with_delivery_quantifier("root_early", &control, |evaluator, body| {
            let trigger = armed.clone();
            data::observe_iterations(move |_, _, phase, _| {
                if phase == "delivery_root_fold_closed" {
                    trigger.set(true);
                }
            });
            let mut progress = delivery::RootProgress::default();
            let result = evaluator.closed_root_answer(&[], body, &mut progress);
            data::clear_iteration_observer();
            assert!(matches!(result, Err(Failure::Stop(Signal::Int))));
            assert_eq!(progress.closed_body.as_ref().unwrap().truth, Some(false));
            assert_eq!(
                progress.closed_body.as_ref().unwrap().counterexamples.len(),
                1
            );
            assert!(evaluator.graph.iterations.is_empty());
        });
    }
    #[test]
    fn delivery_closed_batch_owns_each_root_and_rejects_full_consumers_upfront() {
        let control = quiet();
        let asks = ["bad=check(Calc.root_early)", "good=evaluate(Calc.full)"];
        let prepared = prepare_observed(in_quantifier_fixture(), &asks, &control).unwrap();
        assert!(delivery::closed_roots_eligible(&prepared));
        let plan = delivery::closed_root_plan(&prepared, &control).unwrap();
        let run = delivery::evaluate_closed_roots(prepared, &control, plan);
        assert_eq!(run.status, "complete", "{:?}", run.issues);
        assert!(run.tail.is_none());
        assert!(run.has_nodes);
        assert!(
            matches!(&run.answers[0], delivery::DeliveryAnswer::Closed(answer) if answer.status == Decision::Refuted && answer.counterexamples.len() == 2)
        );
        assert!(
            matches!(&run.answers[1], delivery::DeliveryAnswer::Closed(answer) if answer.status == Decision::Established && answer.value.as_ref().unwrap().scalar.as_ref() == &Scalar::Bool(true))
        );
        for asks in [
            vec!["value=evaluate(Calc.argument_call)"],
            vec!["value=evaluate(Calc.nested)"],
            vec!["value=evaluate(Calc.full)", "later=evaluate(Calc.later)"],
        ] {
            let prepared = prepare_observed(in_quantifier_fixture(), &asks, &control).unwrap();
            assert!(!delivery::closed_roots_eligible(&prepared));
        }
        let missing =
            numeric_recheck_fixture(&["q"], "view full():Bool=forall n in list<Z>[1,2] . n>0;");
        let prepared = prepare_observed(missing, &["value=evaluate(Calc.full)"], &control).unwrap();
        assert!(delivery::closed_roots_eligible(&prepared));
    }
    #[test]
    fn delivery_closed_batch_stop_after_commit_preserves_answer_and_skips_later_roots() {
        use std::{cell::Cell, rc::Rc};
        let armed = Rc::new(Cell::new(false));
        let trigger = armed.clone();
        let control = Control::new(move |_| trigger.get().then_some(Signal::Term));
        let prepared = prepare_observed(
            in_quantifier_fixture(),
            &["bad=check(Calc.root_early)", "good=evaluate(Calc.full)"],
            &control,
        )
        .unwrap();
        let trigger = armed.clone();
        data::observe_iterations(move |_, _, phase, index| {
            if phase == "delivery_answer_committed" && index == 0 {
                trigger.set(true);
            }
        });
        let plan = delivery::closed_root_plan(&prepared, &control).unwrap();
        let run = delivery::evaluate_closed_roots(prepared, &control, plan);
        data::clear_iteration_observer();
        assert_eq!(run.status, "interrupted");
        assert!(run.tail.is_none());
        assert!(
            matches!(&run.answers[0], delivery::DeliveryAnswer::Closed(answer) if answer.status == Decision::Refuted)
        );
        assert!(
            matches!(&run.answers[1], delivery::DeliveryAnswer::Recorded(answer) if answer.status == Decision::Undetermined && answer.outputs.is_empty())
        );
    }
    #[test]
    fn delivery_closed_batch_stop_retains_one_current_tail_and_owned_previous_body() {
        use std::{cell::Cell, rc::Rc};
        let armed = Rc::new(Cell::new(false));
        let trigger = armed.clone();
        let control = Control::new(move |_| trigger.get().then_some(Signal::Int));
        let prepared = prepare_observed(
            in_quantifier_fixture(),
            &["bad=check(Calc.root_early)"],
            &control,
        )
        .unwrap();
        let closed = Rc::new(Cell::new(false));
        let trigger = armed.clone();
        data::observe_iterations(move |_, context, phase, _| {
            if phase == "delivery_body_closed" {
                closed.set(true);
            }
            if closed.get() && context.iteration.is_some() && phase == "ordinary_source" {
                trigger.set(true);
            }
        });
        let plan = delivery::closed_root_plan(&prepared, &control).unwrap();
        let run = delivery::evaluate_closed_roots(prepared, &control, plan);
        data::clear_iteration_observer();
        assert_eq!(run.status, "interrupted");
        let tail = run.tail.unwrap();
        assert_eq!(run.recorded_iterations, 1);
        assert!(!tail.retained.root_complete);
        assert!(!tail.retained.scope.quantifiers.is_empty());
        let delivery::DeliveryAnswer::Recorded(answer) = &run.answers[0] else {
            unreachable!()
        };
        let mut mapped = tail.retained.references.map_scope(&answer.scope).unwrap();
        mapped.merge(&tail.retained.scope);
        assert_eq!(mapped.quantifiers.len(), 1);
        assert!(mapped.quantifiers[0].domain.is_some());
        assert!(
            matches!(&run.answers[0], delivery::DeliveryAnswer::Recorded(answer) if answer.status == Decision::Undetermined && answer.evidence.is_empty())
        );
    }
    #[test]
    fn delivery_closed_batch_internal_failure_retains_only_previously_sealed_roots() {
        let asks = ["first=check(Calc.root_early)", "second=evaluate(Calc.full)"];
        for failed in ["first", "second"] {
            let raw_control = quiet();
            let raw_prepared =
                prepare_observed(in_quantifier_fixture(), &asks, &raw_control).unwrap();
            let raw = evaluate_observed_with_validator(
                raw_prepared,
                &raw_control,
                |environment, graph, request, answer| {
                    environment.validate_answer(graph, request, answer)?;
                    if request.id == failed {
                        Err(internal!("fixture root rejection").into())
                    } else {
                        Ok(())
                    }
                },
            )
            .unwrap();
            let control = quiet();
            let prepared = prepare_observed(in_quantifier_fixture(), &asks, &control).unwrap();
            let run = delivery::evaluate_closed_roots_with_check(prepared, &control, |request| {
                if request.id == failed {
                    Err(internal!("fixture root rejection"))
                } else {
                    Ok(())
                }
            });
            assert_eq!(run.status, raw.status(), "{failed}");
            assert!(run.internal);
            assert!(run.tail.is_none());
            assert_eq!(run.has_nodes, raw.has_nodes(), "{failed}");
            assert_eq!(run.has_nodes, failed == "second");
            for (closed, raw) in run.answers.iter().zip(&raw.answers) {
                match closed {
                    delivery::DeliveryAnswer::Closed(answer) => {
                        assert_eq!(answer.status, raw.status)
                    }
                    delivery::DeliveryAnswer::Recorded(answer) => {
                        assert_eq!(answer.status, raw.status);
                        assert!(answer.outputs.is_empty());
                        assert_eq!(answer.scope, Scope::default());
                    }
                }
            }
            let Json::Obj(ref summary) =
                crate::observed::delivery::summary_for_closed_run_test(run)
            else {
                panic!("internal failure summary");
            };
            let Json::Arr(answers) = &summary["answers"] else {
                panic!("summary answers");
            };
            for answer in answers.iter().skip(usize::from(failed == "second")) {
                let Json::Obj(answer) = answer else {
                    panic!("answer")
                };
                assert_eq!(answer["status"], Json::str("undetermined"));
                assert_eq!(answer["outputs"], Json::obj([] as [(&str, Json); 0]));
                assert!(!answer.contains_key("applicability"));
            }
        }
    }
    #[test]
    fn delivery_closed_map_application_keeps_failed_conditions_and_applicability() {
        let fixture = application_fixture::owned("known");
        let script = format!(
            "{} view small():Z=1; law required root(m:Reservations.Migration,x:Reservations.State):forall item in list<Reservations.State>[x] . m.states(item)=item;",
            application_fixture::OWNED_SCRIPT
        );
        let law = String::from_utf8(fixture.law().bytes().to_vec())
            .unwrap()
            .replace(application_fixture::OWNED_SCRIPT, &script);
        let input = InputSources::from_bytes(
            fixture
                .definitions()
                .iter()
                .map(|definition| definition.bytes().to_vec())
                .collect(),
            law.into_bytes(),
            fixture.archmap().bytes().to_vec(),
        );
        for subject in ["p", "r"] {
            let ask = format!("root=check(Applications.root,m=@v/m,x=@v/{subject})");
            let raw_control = quiet();
            let raw = evaluate_observed_bytes(input.clone(), &[&ask], &raw_control).unwrap();
            let control = quiet();
            let prepared = prepare_observed(input.clone(), &[&ask], &control).unwrap();
            assert!(delivery::closed_roots_eligible(&prepared));
            let plan = delivery::closed_root_plan(&prepared, &control).unwrap();
            let run = delivery::evaluate_closed_roots(prepared, &control, plan);
            assert_eq!(run.status, raw.status(), "{subject}: {:?}", run.issues);
            let delivery::DeliveryAnswer::Closed(answer) = &run.answers[0] else {
                panic!("closed map root")
            };
            assert_eq!(answer.status, raw.answers[0].status);
            assert_eq!(answer.applicability, "applicable");
            if subject == "r" {
                let prepared = prepare_observed(input.clone(), &[&ask], &control).unwrap();
                let solo = crate::observed::evaluate_for_delivery(prepared, &control).unwrap();
                let summary = solo.summary_wire(solo.status(), 2, &solo.issues_wire());
                assert!(
                    summary
                        .canonical()
                        .contains(r#""details":{"construction":"evaluation"}"#)
                );
                assert_eq!(answer.status, Decision::Undetermined);
                assert!(answer.value.is_none());
                assert!(answer.counterexamples.is_empty());
                assert!(
                    answer
                        .reasons
                        .iter()
                        .any(|reason| matches!(reason.kind, ReasonKindOf::ConditionFailed { .. }))
                );
            } else {
                assert_eq!(answer.status, Decision::Refuted);
                assert_eq!(answer.counterexamples.len(), 2);
            }
            assert!(run.tail.is_none());
            let asks = [
                "source=evaluate(Applications.small)",
                "needed=needed($source)",
                &ask,
            ];
            let raw = evaluate_observed_bytes(input.clone(), &asks, &quiet()).unwrap();
            let control = quiet();
            let prepared = prepare_observed(input.clone(), &asks, &control).unwrap();
            let actual = crate::observed::evaluate_for_delivery(prepared, &control).unwrap();
            let code = if subject == "r" { 2 } else { 1 };
            assert_eq!(
                actual.summary_wire(actual.status(), code, &actual.issues_wire()),
                raw.summary_wire(raw.status(), code, &raw.issues_wire()),
                "{subject}",
            );
            if subject == "r" {
                let summary = actual.summary_wire(actual.status(), code, &actual.issues_wire());
                assert!(
                    !summary
                        .canonical()
                        .contains(r#""details":{"construction":"evaluation"}"#)
                );
            }
        }
    }
    fn in_quantifier_fixture() -> InputSources {
        numeric_recheck_fixture(
            &[],
            r#"
 law required root_early(): forall n in list<Z>[1,2] . n>1;
 view all(): Bool = forall n in list<Z>[1,1,2] . n>0;
 view empty(): Bool = exists q in list<Q>[] . q>rat(0,1);
 view negative(s: Sample): Bool = forall r in list<Sample>[s,s] . r.p;
 law required called(x: Sample): negative(x);
 law required both(x: Sample): negative(x) and negative(x);
 view echo(b: Bool): Bool = forall item in list<Bool>[b] . item;
 view argument_call(): Bool = echo(echo(true));
 view nested(): Bool = let y=1 in forall x in list<Z>[1,2] . exists z in set { k+1 | k in list<Z>[1,2] } . match x { held => z>held+y-1; };
 view observe(s: Sample): Q = s.q;
 view full(): Bool = forall n in list<Z>[1,2] . n>0;
 view early(): Bool = forall n in list<Z>[1,2] . n>1;
 view later(): Z = 9;
"#,
        )
    }
    fn in_quantifier_example(requests: &[&str]) -> ObservedEvaluation {
        evaluate_observed_bytes(in_quantifier_fixture(), requests, &quiet()).unwrap()
    }
    fn in_domain(result: &ObservedEvaluation, request: usize) -> usize {
        result
            .nodes
            .iter()
            .enumerate()
            .find_map(|(index, node)| {
                (result.contexts[index].request == request && node.ty == NodeType::Domain)
                    .then_some(index)
            })
            .unwrap()
    }
    fn finite_instances(nodes: &mut [Node], index: usize, instances: Vec<NodeRef>) {
        let source = nodes[index].arguments[0];
        let Some(Payload::FiniteExhaustion {
            domain,
            instances: actual,
            ..
        }) = &mut nodes[index].payload
        else {
            unreachable!()
        };
        *actual = instances.clone();
        let domain = *domain;
        nodes[index].arguments = std::iter::once(source)
            .chain([domain])
            .chain(instances)
            .collect();
    }
    #[test]
    fn in_quantifier_exhaustion_rechecks_coverage_body_kind_and_binder_at_prefix() {
        let result = in_quantifier_example(&[
            "value=evaluate(Calc.all)",
            "nested=evaluate(Calc.nested)",
            "argument=evaluate(Calc.argument_call)",
        ]);
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        // 網羅の再検査の代表: 網羅証拠から本体を1件落とすと核が拒否する。
        let proof = result
            .nodes
            .iter()
            .position(|node| matches!(&node.payload, Some(Payload::FiniteExhaustion { .. })))
            .unwrap();
        let Some(Payload::FiniteExhaustion { instances, .. }) = &result.nodes[proof].payload else {
            unreachable!()
        };
        let mut bodies = instances.clone();
        bodies.pop();
        let mut changed = result.nodes[..=proof].to_vec();
        finite_instances(&mut changed, proof, bodies);
        rejects_named_prefix(&result, &changed);
    }
    fn iteration_binder_scalar_for_name(result: &ObservedEvaluation) -> usize {
        result.nodes.iter().enumerate().find_map(|(index,node)|{
            (result.contexts[index].iteration==Some(0) && matches!(node.scalar_payload(),Some(_)) && matches!(&node.rule,Rule::Input {kind:"law",location:Location::Law {span}} if result.prepared.inputs().sources().law().bytes().get(span.0..span.1)==Some(b"bit".as_slice()))).then_some(index)
        }).unwrap()
    }
    #[test]
    fn in_quantifier_callee_counterexamples_keep_actual_formals_and_reject_foreign_producers() {
        let result = in_quantifier_example(&[
            "first=check(Calc.called,x=@v/sample)",
            "again=check(Calc.called,x=@v/sample)",
            "both=check(Calc.both,x=@v/sample)",
        ]);
        assert_eq!(result.status(), "complete", "{:?}", result.issues);
        assert!(
            result
                .answers
                .iter()
                .all(|answer| answer.status == Decision::Refuted)
        );
        // calleeの反例は実引数の束縛と偽の値を持ち、各回答の証拠に残る。
        let counters: Vec<_> = result
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(index, node)| {
                (node.arguments.len() == 3
                    && matches!(&node.payload, Some(Payload::Counterexample { .. })))
                .then_some(index)
            })
            .collect();
        assert!(!counters.is_empty());
        for counter in &counters {
            let Some(Payload::Counterexample { bindings, left, .. }) =
                &result.nodes[*counter].payload
            else {
                unreachable!()
            };
            assert_eq!(
                bindings.iter().map(|b| b.name.as_str()).collect::<Vec<_>>(),
                vec!["s", "r"]
            );
            assert_eq!(data_scalar_at(&result, left.0), &Scalar::Bool(false));
            assert!(
                result.answers[result.contexts[*counter].request]
                    .evidence
                    .contains(&NodeRef(*counter))
            );
        }
    }
    #[test]
    fn plain_ref_actual_roster_construction_domain_and_recheck_stops() {
        quantifier_actual_phases_preserve_stops();
    }
    fn finite_completion_fixture(body: &str, missing_q: bool) -> InputSources {
        let definitions = r#"{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0","vocabularies":[{"semantics":"archsig/0.6.0","namespace":"ClosedValue","version":"1","dependencies":[],"declarations":[
{"kind":"data","name":"ClosedValue.D","meaning":"有限の構造値。","constructors":[{"name":"Off","arguments":[],"meaning":"不活性。"},{"name":"On","arguments":["Bool"],"meaning":"真偽を持つ。"}]},
{"kind":"data","name":"ClosedValue.Twin","meaning":"別型の構造値。","constructors":[{"name":"Off","arguments":[],"meaning":"不活性。"},{"name":"On","arguments":["Bool"],"meaning":"真偽を持つ。"}]},
{"kind":"entity","name":"ClosedValue.Sample","meaning":"有限構造値を観測する対象。","parameters":[],"fields":[{"name":"u","type":"Unit","meaning":"単位。"},{"name":"t","type":["Tuple","Bool",["Fp","2"]],"meaning":"組。"},{"name":"o","type":["Option","Bool"],"meaning":"選択。"},{"name":"k","type":["Set","Bool"],"meaning":"集合。"},{"name":"d","type":["Data","ClosedValue.D"],"meaning":"構造値。"},{"name":"f","type":["Fp","2"],"meaning":"二元体。"},{"name":"q","type":"Q","meaning":"有理数。"}],"alignments":[]}]}]}"#;
        let checked = archsig_input::definition::check_definitions(&[(
            "definition0",
            definitions.as_bytes(),
        )])
        .unwrap();
        let digest = &checked.vocabularies()["ClosedValue"].digest;
        let law = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0"; reading Calc {{ use vocabulary ClosedValue version "1" digest "{digest}"; {body} }}"#
        );
        let atoms = if missing_q {
            ""
        } else {
            r#"{"id":"q","subject":"sample","field":"ClosedValue.Sample.q","value":["-2","3"],"origin":"values"}"#
        };
        let map = format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[{{"namespace":"ClosedValue","version":"1","digest":"{digest}"}}],"sources":[{{"id":"scan","uri":"urn:fixture:closed-value","revision":"r1","digest":"sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}}],"origins":[{{"id":"base","mode":"observed","method":"対象を観測する。","locations":[{{"source":"scan","path":"state.model","span":[0,1]}}]}},{{"id":"values","mode":"observed","method":"有理数を観測する。","locations":[{{"source":"scan","path":"values.model","span":[2,3]}}]}}],"snapshots":[{{"id":"v","origin":"base","subjects":[{{"id":"sample","type":"ClosedValue.Sample","origin":"base"}}],"atoms":[{atoms}]}}]}}"#
        );
        InputSources::from_bytes(
            vec![definitions.as_bytes().to_vec()],
            law.into_bytes(),
            map.into_bytes(),
        )
    }
    fn finite_completion_example(body: &str, asks: &[&str]) -> ObservedEvaluation {
        let result =
            evaluate_observed_bytes(finite_completion_fixture(body, false), asks, &quiet())
                .unwrap();
        assert_ne!(result.status(), "error", "{:?}", result.issues);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        result
    }
    fn finite_completion_domain(
        result: &ObservedEvaluation,
        answer: usize,
        count: usize,
        ty: Type,
    ) -> (usize, usize, Vec<NodeRef>) {
        let root = result.answers[answer].outputs["evaluation"].0;
        let domain = result.nodes[root].arguments[1].0;
        let Some(Payload::Domain {
            ty: actual,
            elements,
        }) = &result.nodes[domain].payload
        else {
            unreachable!()
        };
        assert_eq!(actual, &ty);
        assert_eq!(elements.len(), count);
        assert_eq!(result.nodes[domain].arguments[1..], *elements);
        (root, domain, elements.clone())
    }
    fn finite_completion_field_scalars(result: &ObservedEvaluation, bytes: &[u8]) -> Vec<usize> {
        let law = result.prepared.inputs().sources().law().bytes();
        let (base_name, field_name) = std::str::from_utf8(bytes).unwrap().split_once('.').unwrap();
        result
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(index, node)| {
                let context = result.contexts[index];
                let case = context.case?;
                let Some(value) = node.scalar_payload() else {
                    return None;
                };
                let (span, source, owner, assigned) = match (&node.rule, node.arguments.as_slice())
                {
                    // Current field Scalars keep their actual Source/base Eval and
                    // the exact selected completion projection internally.
                    (
                        Rule::FieldValue {
                            kind: "law",
                            location: Some(Location::Law { span }),
                        },
                        [source, base, assigned],
                    ) => {
                        if result.contexts[base.0] != context || base.0 >= index {
                            return None;
                        }
                        let Some(Payload::Evaluation {
                            expression,
                            bindings,
                            value: Some(owner),
                            ..
                        }) = &result.nodes[base.0].payload
                        else {
                            return None;
                        };
                        let Some(Payload::Expression {
                            location: Location::Law { span: base_span },
                            bindings: source_bindings,
                            ..
                        }) = &result.nodes[expression.0].payload
                        else {
                            return None;
                        };
                        let Some(Payload::Expression {
                            bindings: actual, ..
                        }) = &result.nodes[source.0].payload
                        else {
                            return None;
                        };
                        if law.get(base_span.0..base_span.1) != Some(base_name.as_bytes())
                            || bindings != actual
                            || source_bindings != actual
                            || expression.0 >= base.0
                            || owner.0 >= base.0
                        {
                            return None;
                        }
                        (*span, *source, *owner, *assigned)
                    }
                    // Retain the old exact shape for a legacy Context; do not treat
                    // unrelated Law Scalars as completion field occurrences.
                    (
                        Rule::Input {
                            kind: "law",
                            location: Location::Law { span },
                        },
                        [source, owner, assigned],
                    ) => (*span, *source, *owner, *assigned),
                    _ => return None,
                };
                if law.get(span.0..span.1) != Some(bytes)
                    || source.0 >= index
                    || owner.0 >= index
                    || assigned.0 >= index
                    || result.contexts[source.0] != context
                    || node.ty != NodeType::Value(value.ty())
                {
                    return None;
                }
                let Some(Payload::Expression {
                    location: Location::Law { span: source_span },
                    parameters,
                    ..
                }) = &result.nodes[source.0].payload
                else {
                    return None;
                };
                if *source_span != span
                    || !parameters.is_empty()
                    || result.nodes[source.0].ty != NodeType::Expression(value.ty())
                {
                    return None;
                }
                let Some(Scalar::Subject {
                    snapshot,
                    subject,
                    entity,
                }) = result.nodes[owner.0].scalar_payload()
                else {
                    return None;
                };
                let record = &result.cases[case];
                let Some(Payload::CompletionSeed { fields, .. }) =
                    &result.nodes[record.seed.0].payload
                else {
                    return None;
                };
                let field = format!("{entity}.{field_name}");
                let position = fields.iter().position(|fact| {
                    fact.snapshot == *snapshot
                        && fact.subject == *subject
                        && fact.field.as_deref() == Some(field.as_str())
                })?;
                if record.values.get(position) != Some(&assigned)
                    || result.nodes[assigned.0].payload != Some(Payload::scalar(value.clone()))
                {
                    return None;
                }
                Some(index)
            })
            .collect()
    }
    fn replace_completion_scalar(nodes: &mut [Node], target: usize, value: Scalar) {
        nodes[target].ty = NodeType::Value(value.ty());
        nodes[target].payload = Some(Payload::scalar(value));
    }
    #[test]
    fn finite_completion_unit_keeps_one_member_missing_and_typed_projection() {
        let result = finite_completion_example(
            "view read(s:Sample):Unit=s.u;",
            &["first=evaluate(Calc.read,s=@v/sample)"],
        );
        assert_eq!(result.status(), "complete");
        let (_, _, members) = finite_completion_domain(&result, 0, 1, Type::Unit);
        assert_eq!(data_scalar_at(&result, members[0].0), &Scalar::Unit);
        let answer = &result.answers[0];
        assert_eq!(
            data_scalar_at(&result, answer.outputs["value"].0),
            &Scalar::Unit
        );
        assert!(
            answer
                .reasons
                .iter()
                .flat_map(|r| &r.missing)
                .any(|fact| fact.field.as_deref() == Some("ClosedValue.Sample.u"))
        );
        assert!(answer.evidence.iter().any(|r|matches!(&result.nodes[r.0].payload,Some(Payload::FiniteExhaustion {checked:1,instances,..}) if instances.len()==1)));
        completion_mutation(&result, members[0].0, |nodes| {
            replace_completion_scalar(nodes, members[0].0, Scalar::Bool(false))
        });
        let fields = finite_completion_field_scalars(&result, b"s.u");
        assert_eq!(fields.len(), 1);
        let field = fields[0];
        let projection = result.nodes[field].arguments[2].0;
        completion_mutation(&result, projection, |nodes| {
            replace_completion_scalar(nodes, projection, Scalar::Bool(false))
        });
        completion_mutation(&result, field, |nodes| {
            replace_completion_scalar(nodes, field, Scalar::Bool(false))
        });
    }
    #[test]
    fn finite_completion_data_members_recheck_constructor_family_arity_and_payload() {
        let result = finite_completion_example(
            "view read(s:Sample):D=s.d;",
            &["first=evaluate(Calc.read,s=@v/sample)"],
        );
        assert_eq!(result.status(), "partial");
        let (_, _, members) =
            finite_completion_domain(&result, 0, 3, Type::Data("ClosedValue.D".into()));
        let member = members
            .iter()
            .find(|r| matches!(data_scalar_at(&result,r.0),Scalar::Data {args,..} if args.len()==1))
            .unwrap()
            .0;
        for variant in 0..4 {
            completion_mutation(&result, member, |nodes| {
                let Some(Scalar::Data { constructor, args }) = nodes[member].scalar_payload_mut()
                else {
                    unreachable!()
                };
                match variant {
                    0 => {
                        *constructor = crate::observed::result::DataConstructor::new(
                            "ClosedValue.D",
                            "ClosedValue.D.Forged".into(),
                        )
                        .expect("valid Data constructor")
                    }
                    1 => {
                        *constructor = crate::observed::result::DataConstructor::new(
                            "ClosedValue.Twin",
                            "ClosedValue.Twin.On".into(),
                        )
                        .expect("valid Data constructor");
                        nodes[member].ty = NodeType::Value(Type::Data("ClosedValue.Twin".into()));
                    }
                    2 => args.clear(),
                    _ => args[0] = Scalar::Unit,
                }
            });
        }
        let fields = finite_completion_field_scalars(&result, b"s.d");
        assert_eq!(fields.len(), 3);
        let projection = result.nodes[fields[1]].arguments[2].0;
        completion_mutation(&result, projection, |nodes| {
            let Some(Scalar::Data { constructor, .. }) = nodes[projection].scalar_payload_mut()
            else {
                unreachable!()
            };
            *constructor = crate::observed::result::DataConstructor::new(
                "ClosedValue.D",
                "ClosedValue.D.Forged".into(),
            )
            .expect("valid Data constructor");
        });
        completion_mutation(&result, fields[1], |nodes| {
            let Some(Scalar::Data { args, .. }) = nodes[fields[1]].scalar_payload_mut() else {
                unreachable!()
            };
            args.push(Scalar::Unit);
        });
        let pair = result.answers[0]
            .evidence
            .iter()
            .find(|r| {
                matches!(
                    &result.nodes[r.0].payload,
                    Some(Payload::CompletionPair { .. })
                )
            })
            .unwrap()
            .0;
        rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=pair]).unwrap();
    }
    #[test]
    fn finite_completion_tuple_field_is_one_slot_and_rechecks_nested_order() {
        let result = finite_completion_example(
            "view stable(s:Sample):Bool=(s.t.0,s.t.1)=s.t;",
            &["first=evaluate(Calc.stable,s=@v/sample)"],
        );
        assert_eq!(result.status(), "complete");
        let (_, domain, members) = finite_completion_domain(
            &result,
            0,
            4,
            Type::Tuple(vec![Type::Bool, Type::Fp("2".into())]),
        );
        let seed = result.nodes[domain].arguments[0].0;
        assert!(
            matches!(&result.nodes[seed].payload,Some(Payload::CompletionSeed {fields,..}) if fields.len()==1 && fields[0].field.as_deref()==Some("ClosedValue.Sample.t"))
        );
        for variant in 0..3 {
            completion_mutation(&result, members[0].0, |nodes| {
                let Some(Scalar::Tuple(items)) = nodes[members[0].0].scalar_payload_mut() else {
                    unreachable!()
                };
                match variant {
                    0 => items.swap(0, 1),
                    1 => items[0] = Scalar::Tuple(vec![items[0].clone(), Scalar::Unit]),
                    _ => items[1] = Scalar::Bool(false),
                }
            });
        }
        let fields = finite_completion_field_scalars(&result, b"s.t");
        assert_eq!(fields.len(), 12);
        let projection = result.nodes[fields[0]].arguments[2].0;
        completion_mutation(&result, projection, |nodes| {
            let Some(Scalar::Tuple(items)) = nodes[projection].scalar_payload_mut() else {
                unreachable!()
            };
            items.swap(0, 1);
        });
        let source = result.nodes[fields[0]].arguments[0].0;
        completion_mutation(&result, source, |nodes| {
            let Some(Payload::Expression { bindings, .. }) = &mut nodes[source].payload else {
                unreachable!()
            };
            bindings[0].name = "foreign".into();
        });
    }
    #[test]
    fn finite_completion_option_members_keep_none_some_and_element_type() {
        let result = finite_completion_example(
            "view read(s:Sample):Option<Bool> = s.o;",
            &["first=evaluate(Calc.read,s=@v/sample)"],
        );
        assert_eq!(result.status(), "partial");
        let (_, domain, members) =
            finite_completion_domain(&result, 0, 3, Type::Option(Box::new(Type::Bool)));
        let none = members
            .iter()
            .find(|r| {
                matches!(
                    data_scalar_at(&result, r.0),
                    Scalar::Option { value: None, .. }
                )
            })
            .unwrap()
            .0;
        let some = members
            .iter()
            .find(|r| {
                matches!(
                    data_scalar_at(&result, r.0),
                    Scalar::Option { value: Some(_), .. }
                )
            })
            .unwrap()
            .0;
        completion_mutation(&result, none, |nodes| {
            replace_completion_scalar(
                nodes,
                none,
                Scalar::Option {
                    element: Type::Fp("2".into()),
                    value: None,
                },
            )
        });
        // member単独は型の任意の元を主張する。別の正当なtagへの変更は
        // 元Domainが主張する全域coverageとの不整合として照合する。
        completion_mutation(&result, domain, |nodes| {
            replace_completion_scalar(
                nodes,
                none,
                Scalar::Option {
                    element: Type::Bool,
                    value: Some(Box::new(Scalar::Bool(false))),
                },
            )
        });
        completion_mutation(&result, some, |nodes| {
            let Some(Scalar::Option { value, .. }) = nodes[some].scalar_payload_mut() else {
                unreachable!()
            };
            *value = Some(Box::new(Scalar::Unit));
        });
        let fields = finite_completion_field_scalars(&result, b"s.o");
        assert_eq!(fields.len(), 3);
        let projection = result.nodes[fields[0]].arguments[2].0;
        completion_mutation(&result, projection, |nodes| {
            replace_completion_scalar(
                nodes,
                projection,
                Scalar::Option {
                    element: Type::Bool,
                    value: Some(Box::new(Scalar::Bool(true))),
                },
            )
        });
    }
    #[test]
    fn finite_completion_set_members_reject_duplicates_and_accept_extensional_order() {
        let result = finite_completion_example(
            "view stable(s:Sample):Bool=count(s.k)>=0;",
            &["first=evaluate(Calc.stable,s=@v/sample)"],
        );
        assert_eq!(result.status(), "complete");
        let (_, domain, members) =
            finite_completion_domain(&result, 0, 4, Type::Set(Box::new(Type::Bool)));
        let member = members
            .iter()
            .find(
                |r| matches!(data_scalar_at(&result,r.0),Scalar::Set {items,..} if items.len()==2),
            )
            .unwrap()
            .0;
        for variant in 0..3 {
            let target = if variant == 2 { domain } else { member };
            completion_mutation(&result, target, |nodes| {
                let Some(Scalar::Set { element, items }) = nodes[member].scalar_payload_mut()
                else {
                    unreachable!()
                };
                match variant {
                    0 => items.push(items[0].clone()),
                    1 => *element = Type::Fp("2".into()),
                    _ => {
                        items.pop();
                    }
                }
            });
        }
        let fields = finite_completion_field_scalars(&result, b"s.k");
        assert_eq!(fields.len(), 4);
        let field = *fields
            .iter()
            .find(
                |i| matches!(data_scalar_at(&result,**i),Scalar::Set {items,..} if items.len()==2),
            )
            .unwrap();
        let projection = result.nodes[field].arguments[2].0;
        completion_mutation(&result, projection, |nodes| {
            let Some(Scalar::Set { items, .. }) = nodes[projection].scalar_payload_mut() else {
                unreachable!()
            };
            items.push(items[0].clone());
        });
        for target in [member, projection, field] {
            rebuild_for_origin_and_support_recheck(&result, &result.nodes[..=target]).unwrap();
            let mut reordered = result.nodes.clone();
            let Some(Scalar::Set { items, .. }) = reordered[target].scalar_payload_mut() else {
                unreachable!()
            };
            items.reverse();
            assert_ne!(
                format!("{:?}", reordered[target]),
                format!("{:?}", result.nodes[target])
            );
            rebuild_for_origin_and_support_recheck(&result, &reordered[..=target]).unwrap();
            rebuild_for_origin_and_support_recheck(&result, &reordered).unwrap();
        }
    }
    #[test]
    fn finite_completion_products_keep_outer_slot_tuple_and_six_assignments() {
        let result = finite_completion_example(
            "view mixed(s:Sample):(Option<Bool>,Fp(2))=(s.o,s.f);",
            &["first=evaluate(Calc.mixed,s=@v/sample)"],
        );
        assert_eq!(result.status(), "partial");
        let (_, domain, members) = finite_completion_domain(
            &result,
            0,
            6,
            Type::Tuple(vec![
                Type::Fp("2".into()),
                Type::Option(Box::new(Type::Bool)),
            ]),
        );
        let seed = result.nodes[domain].arguments[0].0;
        assert!(
            matches!(&result.nodes[seed].payload,Some(Payload::CompletionSeed {fields,..}) if fields.len()==2 && fields[0].field.as_deref()==Some("ClosedValue.Sample.f") && fields[1].field.as_deref()==Some("ClosedValue.Sample.o"))
        );
        completion_mutation(&result, members[0].0, |nodes| {
            let Some(Scalar::Tuple(items)) = nodes[members[0].0].scalar_payload_mut() else {
                unreachable!()
            };
            items.swap(0, 1);
        });
        for variant in 0..3 {
            completion_mutation(&result, domain, |nodes| {
                let Some(Payload::Domain { ty, elements }) = &mut nodes[domain].payload else {
                    unreachable!()
                };
                match variant {
                    0 => {
                        *ty = Type::Tuple(vec![
                            Type::Option(Box::new(Type::Bool)),
                            Type::Fp("2".into()),
                        ])
                    }
                    1 => {
                        elements.pop();
                        nodes[domain].arguments.pop();
                    }
                    _ => {
                        elements[1] = elements[0];
                        nodes[domain].arguments[2] = nodes[domain].arguments[1];
                    }
                }
            });
        }
        completion_mutation(&result, seed, |nodes| {
            let Some(Payload::CompletionSeed {
                fields, sources, ..
            }) = &mut nodes[seed].payload
            else {
                unreachable!()
            };
            fields.swap(0, 1);
            sources.swap(0, 1);
            let len = nodes[seed].arguments.len();
            nodes[seed].arguments.swap(len - 2, len - 1);
        });
    }
    #[test]
    fn finite_completion_data_families_check_all_rows_before_case_coverage() {
        finite_completion_data_family_example();
    }
    fn finite_completion_data_family_example() -> (ObservedEvaluation, usize) {
        let result = finite_completion_example(
            "law required related(s:Sample,b:D):b=s.d;",
            &["family=check(Calc.related,s=@v/sample)"],
        );
        assert_eq!(result.status(), "complete");
        assert_eq!(result.answers[0].status, Decision::Refuted);
        let proof = result.answers[0]
            .evidence
            .iter()
            .find(|r| {
                matches!(
                    &result.nodes[r.0].payload,
                    Some(Payload::FiniteExhaustion { .. })
                )
            })
            .unwrap()
            .0;
        let Some(Payload::FiniteExhaustion {
            instances, checked, ..
        }) = &result.nodes[proof].payload
        else {
            unreachable!()
        };
        assert_eq!(*checked, 3);
        assert_eq!(instances.len(), 3);
        for &case in instances {
            let context = result.contexts[case.0];
            let record = &result.cases[context.case.unwrap()];
            let assignment = data_scalar_at(&result, record.values[0].0);
            assert!(
                matches!(&result.nodes[case.0].payload,Some(Payload::Evaluation {value:Some(v),parts,..}) if data_scalar_at(&result,v.0)==&Scalar::Bool(false) && parts[0].children.len()==3)
            );
            assert!(result.nodes.iter().enumerate().any(|(i,node)|result.contexts[i].case==context.case && matches!(&node.payload,Some(Payload::Counterexample {bindings,..}) if bindings.iter().any(|b|b.name=="b" && data_scalar_at(&result,b.value.0)!=assignment))));
        }
        (result, proof)
    }
    #[test]
    fn finite_completion_data_family_rejects_omitted_case_producer() {
        let (result, proof) = finite_completion_data_family_example();
        completion_mutation(&result, proof, |nodes| {
            let Some(Payload::FiniteExhaustion { instances, .. }) = &mut nodes[proof].payload
            else {
                unreachable!()
            };
            instances.pop();
            nodes[proof].arguments.pop();
        });
    }
    #[test]
    fn finite_completion_option_pairs_recheck_assignment_types_and_case_results() {
        let result = finite_completion_example(
            "view read(s:Sample):Option<Bool> = s.o;",
            &["first=evaluate(Calc.read,s=@v/sample)"],
        );
        assert_eq!(result.status(), "partial");
        let pair = result.answers[0]
            .evidence
            .iter()
            .find(|r| {
                matches!(
                    &result.nodes[r.0].payload,
                    Some(Payload::CompletionPair { .. })
                )
            })
            .unwrap()
            .0;
        let root = result.answers[0].outputs["evaluation"].0;
        let seed = result.nodes[root].arguments[0];
        let third = result
            .cases
            .iter()
            .filter(|case| case.seed == seed)
            .nth(2)
            .unwrap()
            .values[0];
        for variant in 0..3 {
            completion_mutation(&result, pair, |nodes| {
                let Some(Payload::CompletionPair {
                    fields,
                    first,
                    first_result,
                    second_result,
                    ..
                }) = &mut nodes[pair].payload
                else {
                    unreachable!()
                };
                match variant {
                    0 => fields[0].field = Some("ClosedValue.Sample.u".into()),
                    1 => {
                        first[0] = third;
                        nodes[pair].arguments[4] = third;
                    }
                    _ => {
                        *second_result = *first_result;
                        nodes[pair].arguments[3] = nodes[pair].arguments[2];
                    }
                }
            });
        }
    }
    #[test]
    fn finite_completion_coverage_stop_keeps_all_cases_without_unfinished_proof() {
        finite_completion_phase_stop("completion_coverage", 0);
    }
    include!("known_answer_completion_tests.rs");
    include!("completion_witness_tests.rs");
    fn finite_completion_phase_stop(phase: &'static str, at: usize) {
        use archsig_input::result::Signal;
        use std::{
            cell::{Cell, RefCell},
            rc::Rc,
        };
        let current = "view current(s:Sample):Bool=s.o=s.o;";
        let body = format!(
            "view seed():Unit=unit; law required prior(s:Sample):false; view hole(s:Sample):Q=s.q; {current}"
        );
        let inputs = finite_completion_fixture(&body, true);
        let ask = "current=evaluate(Calc.current,s=@v/sample)";
        let asks = [
            "seed=evaluate(Calc.seed)",
            "prior=check(Calc.prior,s=@v/sample)",
            "hole=evaluate(Calc.hole,s=@v/sample)",
            ask,
            "later=evaluate(Calc.seed)",
        ];
        let quiet = quiet();
        let prepared = prepare_observed(inputs.clone(), &asks, &quiet).unwrap();
        let declaration = &prepared.inputs().law().declarations()["Calc.current"];
        let target = declaration.span;
        let body_id = match &declaration.signature {
            Signature::View { body, .. } | Signature::Law { body, .. } => *body,
            _ => unreachable!(),
        };
        let body_span = prepared.inputs().law().exprs()[body_id].span;
        let progress = Rc::new(RefCell::new(Vec::new()));
        let observed = progress.clone();
        let normal = evaluate_observed_with_validator(
            prepared,
            &quiet,
            |environment, graph, request, answer| {
                environment.validate_answer(graph, request, answer)?;
                if request.id == "hole" {
                    let observed = observed.clone();
                    data::observe_iterations(move |span, context, operation, index| {
                        if span == target
                            && context.request == 3
                            && context.case.is_none()
                            && operation == phase
                        {
                            observed.borrow_mut().push(index);
                        }
                    });
                }
                Ok(())
            },
        );
        data::clear_iteration_observer();
        let normal = normal.unwrap();
        assert_eq!(normal.status(), "partial", "{:?}", normal.issues);
        assert_eq!(normal.answers[1].status, Decision::Refuted);
        assert!(normal.answers[1].evidence.iter().any(|r| matches!(
            &normal.nodes[r.0].payload,
            Some(Payload::Counterexample { .. })
        )));
        assert_eq!(normal.answers[3].status, Decision::Established);
        assert_eq!(
            &*progress.borrow(),
            if phase == "completion_coverage" {
                &[0][..]
            } else {
                &[0, 1, 2][..]
            }
        );
        let expected = Signal::Term;
        let armed = Rc::new(Cell::new(false));
        let probes = Rc::new(Cell::new(0));
        let frozen = Rc::new(Cell::new(None));
        let (arm, count, freeze) = (armed.clone(), probes.clone(), frozen.clone());
        let control = Control::new(move |checkpoint| {
            count.set(count.get() + 1);
            if arm.replace(false) {
                assert_eq!(checkpoint, Checkpoint::FiniteIteration);
                assert!(freeze.replace(Some(count.get())).is_none());
                Some(Signal::Term)
            } else {
                None
            }
        });
        let prepared = prepare_observed(inputs, &asks, &control).unwrap();
        let seen = Rc::new(RefCell::new(Vec::new()));
        let observed = seen.clone();
        let stopped = evaluate_observed_with_validator(
            prepared,
            &control,
            |environment, graph, request, answer| {
                environment.validate_answer(graph, request, answer)?;
                if request.id == "hole" {
                    let (observed, armed) = (observed.clone(), armed.clone());
                    data::observe_iterations(move |span, context, operation, index| {
                        if span == target
                            && context.request == 3
                            && context.case.is_none()
                            && operation == phase
                        {
                            observed.borrow_mut().push(index);
                            if index == at {
                                armed.set(true);
                            }
                        }
                    });
                }
                Ok(())
            },
        );
        data::clear_iteration_observer();
        let stopped = stopped.unwrap();
        assert_eq!(seen.borrow().last(), Some(&at));
        assert_eq!(control.stop_reason(), Some(expected));
        assert_eq!(stopped.status(), "interrupted", "{:?}", stopped.issues);
        let Json::Obj(ref normal_wire) = normal.wire() else {
            unreachable!()
        };
        let Json::Arr(normal_answers) = &normal_wire["answers"] else {
            unreachable!()
        };
        let Json::Obj(ref stopped_wire) = stopped.wire() else {
            unreachable!()
        };
        let Json::Arr(stopped_answers) = &stopped_wire["answers"] else {
            unreachable!()
        };
        assert_eq!(&stopped_answers[..3], &normal_answers[..3]);
        assert_eq!(stopped.answers[3].status, Decision::Undetermined);
        assert!(stopped.answers[3].outputs.is_empty());
        assert!(stopped.answers[3].evidence.is_empty());
        assert!(
            stopped.answers[3]
                .reasons
                .iter()
                .flat_map(|reason| &reason.missing)
                .any(|fact| fact.field.as_deref() == Some("ClosedValue.Sample.o"))
        );
        assert_eq!(stopped.answers[4].status, Decision::Undetermined);
        assert!(stopped.answers[4].outputs.is_empty());
        for answer in &stopped.answers[3..] {
            let reason = answer
                .reasons
                .iter()
                .find(|r| matches!(&r.kind,ReasonKind::Stop(actual) if actual==&expected))
                .unwrap();
            let Json::Obj(ref wire) = reason.wire() else {
                unreachable!()
            };
            let Json::Obj(ref expected_wire) = expected.issue() else {
                unreachable!()
            };
            assert_eq!(wire.get("details"), expected_wire.get("details"));
        }
        let completed=stopped.nodes.iter().enumerate().filter(|(i,node)|stopped.contexts[*i].request==3 && stopped.contexts[*i].case.is_some() && stopped.contexts[*i].frame.is_none() && stopped.contexts[*i].iteration.is_none() && stopped.contexts[*i].instance.is_none()
            && matches!(&node.payload,Some(Payload::Evaluation {expression,..}) if matches!(&stopped.nodes[expression.0].payload,Some(Payload::Expression {location:Location::Law {span},..}) if *span==body_span))).count();
        assert_eq!(
            completed,
            if phase == "completion_enum" {
                0
            } else if phase == "completion_case" {
                1
            } else {
                3
            }
        );
        assert!(
            !stopped
                .nodes
                .iter()
                .enumerate()
                .any(|(i, node)| stopped.contexts[i].request == 3
                    && matches!(
                        &node.payload,
                        Some(Payload::FiniteExhaustion { .. } | Payload::CompletionPair { .. })
                    ))
        );
        rebuild_for_origin_and_support_recheck(&stopped, &stopped.nodes).unwrap();
        let before = probes.get();
        assert_eq!(probes.get(), before);
    }
    fn fp_completion_fixture(body: &str, missing_q: bool) -> InputSources {
        let definitions = r#"{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0","vocabularies":[{"semantics":"archsig/0.6.0","namespace":"FiniteScalar","version":"1","dependencies":[],"declarations":[{"kind":"entity","name":"FiniteScalar.Sample","meaning":"有限原始値を観測する対象。","parameters":[],"fields":[{"name":"f","type":["Fp","2"],"meaning":"二元体。"},{"name":"g","type":["Fp","3"],"meaning":"三元体。"},{"name":"p","type":"Bool","meaning":"条件。"},{"name":"q","type":"Q","meaning":"有理数。"}],"alignments":[]}]}]}"#;
        let checked = archsig_input::definition::check_definitions(&[(
            "definition0",
            definitions.as_bytes(),
        )])
        .unwrap();
        let digest = &checked.vocabularies()["FiniteScalar"].digest;
        let law = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0"; reading Calc {{ use vocabulary FiniteScalar version "1" digest "{digest}"; {body} }}"#
        );
        let atoms = if missing_q {
            ""
        } else {
            r#"{"id":"q","subject":"sample","field":"FiniteScalar.Sample.q","value":["-2","3"],"origin":"values"}"#
        };
        let map = format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[{{"namespace":"FiniteScalar","version":"1","digest":"{digest}"}}],"sources":[{{"id":"scan","uri":"urn:fixture:finite-scalar","revision":"r1","digest":"sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}}],"origins":[{{"id":"base","mode":"observed","method":"対象を観測する。","locations":[{{"source":"scan","path":"state.model","span":[0,1]}}]}},{{"id":"values","mode":"observed","method":"有理数を観測する。","locations":[{{"source":"scan","path":"values.model","span":[2,3]}}]}}],"snapshots":[{{"id":"v","origin":"base","subjects":[{{"id":"sample","type":"FiniteScalar.Sample","origin":"base"}}],"atoms":[{atoms}]}}]}}"#
        );
        InputSources::from_bytes(
            vec![definitions.as_bytes().to_vec()],
            law.into_bytes(),
            map.into_bytes(),
        )
    }
    fn fp_completion_example(body: &str, asks: &[&str]) -> ObservedEvaluation {
        let result =
            evaluate_observed_bytes(fp_completion_fixture(body, false), asks, &quiet()).unwrap();
        assert_ne!(result.status(), "error", "{:?}", result.issues);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        result
    }
    fn fp_completion_field_scalars(result: &ObservedEvaluation, bytes: &[u8]) -> Vec<usize> {
        let law = result.prepared.inputs().sources().law().bytes();
        result.nodes.iter().enumerate().filter_map(|(index,node)| {
            (result.contexts[index].case.is_some() && node.arguments.len()==3
                && matches!(node.scalar_payload(),Some(Scalar::Fp {..}))
                && matches!(&node.rule, Rule::Input {kind:"law",location:Location::Law {span}} | Rule::FieldValue {kind:"law",location:Some(Location::Law {span})} if &law[span.0..span.1]==bytes)).then_some(index)
        }).collect()
    }
    #[test]
    fn fp_completion_domains_recheck_moduli_members_and_projection_prefixes() {
        let result = fp_completion_example(
            "view stable(s:Sample):Fp(2)=s.f-s.f;",
            &["first=evaluate(Calc.stable,s=@v/sample)"],
        );
        assert_eq!(result.status(), "complete");
        assert_eq!(
            data_scalar_at(&result, result.answers[0].outputs["value"].0),
            &Scalar::Fp {
                modulus: "2".into(),
                value: 0.into()
            }
        );
        let root = result.answers[0].outputs["evaluation"].0;
        let domain = result.nodes[root].arguments[1].0;
        let seed = result.nodes[domain].arguments[0].0;
        let Some(Payload::Domain { ty, elements }) = &result.nodes[domain].payload else {
            unreachable!()
        };
        assert_eq!(ty, &Type::Fp("2".into()));
        assert_eq!(elements.len(), 2);
        for variant in 0..4 {
            completion_mutation(&result, domain, |nodes| match variant {
                0 | 1 => {
                    let Some(Payload::Domain { ty, .. }) = &mut nodes[domain].payload else {
                        unreachable!()
                    };
                    *ty = if variant == 0 {
                        Type::Bool
                    } else {
                        Type::Fp("3".into())
                    };
                }
                2 => {
                    let Some(Payload::Domain { elements, .. }) = &mut nodes[domain].payload else {
                        unreachable!()
                    };
                    elements.pop();
                    nodes[domain].arguments.pop();
                }
                _ => {
                    let Some(Payload::Domain { elements, .. }) = &mut nodes[domain].payload else {
                        unreachable!()
                    };
                    elements[1] = elements[0];
                    nodes[domain].arguments[2] = nodes[domain].arguments[1];
                }
            });
        }
        let member = elements[0].0;
        completion_mutation(&result, member, |nodes| {
            nodes[member].payload = Some(Payload::scalar(Scalar::Fp {
                modulus: "2".into(),
                value: 2.into(),
            }))
        });
        completion_mutation(&result, member, |nodes| {
            nodes[member].ty = NodeType::Value(Type::Bool);
            nodes[member].payload = Some(Payload::scalar(Scalar::Bool(false)));
        });
        let fields = fp_completion_field_scalars(&result, b"s.f");
        assert_eq!(fields.len(), 4);
        for &field in &fields {
            assert!(checked_field_inputs(&result, field).3.is_some());
        }
        let field = fields[0];
        let projection = checked_field_inputs(&result, field).3.unwrap().0;
        for variant in 0..2 {
            completion_mutation(&result, projection, |nodes| {
                let ty = if variant == 0 {
                    Type::Bool
                } else {
                    Type::Fp("3".into())
                };
                nodes[projection].ty = NodeType::Value(ty);
                nodes[projection].payload = Some(Payload::scalar(if variant == 0 {
                    Scalar::Bool(false)
                } else {
                    Scalar::Fp {
                        modulus: "3".into(),
                        value: 0.into(),
                    }
                }));
            });
        }
        completion_mutation(&result, seed, |nodes| {
            let Some(Payload::CompletionSeed { fields, .. }) = &mut nodes[seed].payload else {
                unreachable!()
            };
            fields[0].field = Some("FiniteScalar.Sample.g".into());
        });
        let source = checked_field_inputs(&result, field).0.0;
        completion_mutation(&result, source, |nodes| {
            let Some(Payload::Expression { bindings, .. }) = &mut nodes[source].payload else {
                unreachable!()
            };
            bindings[0].name = "foreign".into();
        });
        let Signature::View { body, .. } =
            &result.prepared.inputs().law().declarations()["Calc.stable"].signature
        else {
            unreachable!()
        };
        let span = result.prepared.inputs().law().exprs()[*body].span;
        completion_mutation(&result, field, |nodes| {
            nodes[field].rule = Rule::Input {
                kind: "law",
                location: Location::Law { span },
            }
        });
    }
    #[test]
    fn fp_completion_mixed_assignments_recheck_slot_order_and_original_types() {
        let result = fp_completion_example(
            "view mixed(s:Sample):(Fp(2),Bool)=(s.f,s.p);",
            &["first=evaluate(Calc.mixed,s=@v/sample)"],
        );
        assert_eq!(result.status(), "partial");
        assert_eq!(result.answers[0].status, Decision::Undetermined);
        let root = result.answers[0].outputs["evaluation"].0;
        let domain = result.nodes[root].arguments[1].0;
        let seed = result.nodes[domain].arguments[0].0;
        let Some(Payload::Domain { ty, elements }) = &result.nodes[domain].payload else {
            unreachable!()
        };
        assert_eq!(ty, &Type::Tuple(vec![Type::Fp("2".into()), Type::Bool]));
        assert_eq!(elements.len(), 4);
        let Some(Payload::CompletionSeed {
            fields, sources, ..
        }) = &result.nodes[seed].payload
        else {
            unreachable!()
        };
        assert_eq!(
            fields
                .iter()
                .map(|f| f.field.as_deref())
                .collect::<Vec<_>>(),
            vec![Some("FiniteScalar.Sample.f"), Some("FiniteScalar.Sample.p")]
        );
        let source_count = sources.len();
        completion_mutation(&result, domain, |nodes| {
            let Some(Payload::CompletionSeed {
                fields, sources, ..
            }) = &mut nodes[seed].payload
            else {
                unreachable!()
            };
            fields.swap(0, 1);
            sources.swap(0, 1);
            let n = nodes[seed].arguments.len();
            nodes[seed]
                .arguments
                .swap(n - source_count, n - source_count + 1);
        });
        completion_mutation(&result, domain, |nodes| {
            let swapped = Type::Tuple(vec![Type::Bool, Type::Fp("2".into())]);
            let Some(Payload::Domain { ty, .. }) = &mut nodes[domain].payload else {
                unreachable!()
            };
            *ty = swapped.clone();
            for member in elements {
                nodes[member.0].ty = NodeType::Value(swapped.clone());
                let Some(Scalar::Tuple(values)) = nodes[member.0].scalar_payload_mut() else {
                    unreachable!()
                };
                values.swap(0, 1);
            }
        });
        let record = result
            .cases
            .iter()
            .find(|record| record.seed == NodeRef(seed))
            .unwrap();
        assert_eq!(record.values.len(), 2);
        assert_eq!(
            result.nodes[record.values[0].0].ty,
            NodeType::Value(Type::Fp("2".into()))
        );
        assert_eq!(
            result.nodes[record.values[1].0].ty,
            NodeType::Value(Type::Bool)
        );
        let projection = record.values[0].0;
        completion_mutation(&result, projection, |nodes| {
            nodes[projection].ty = NodeType::Value(Type::Bool);
            nodes[projection].payload = Some(Payload::scalar(Scalar::Bool(false)));
        });
        let pair = result.answers[0]
            .evidence
            .iter()
            .find(|r| {
                matches!(
                    &result.nodes[r.0].payload,
                    Some(Payload::CompletionPair { .. })
                )
            })
            .unwrap()
            .0;
        completion_mutation(&result, pair, |nodes| {
            let Some(Payload::CompletionPair { fields, .. }) = &mut nodes[pair].payload else {
                unreachable!()
            };
            fields.swap(0, 1);
        });
        for scalar in fp_completion_field_scalars(&result, b"s.f") {
            assert!(
                result.nodes[scalar]
                    .support
                    .is_empty(&archsig_common::control::Control::unlimited())
                    .unwrap()
            );
            assert_eq!(
                result.nodes[scalar].ty,
                NodeType::Value(Type::Fp("2".into()))
            );
        }
    }
    #[test]
    fn fp_completion_pairs_recheck_original_field_assignment_and_result() {
        let result = fp_completion_example(
            "view observe(s:Sample):Fp(3)=s.g;",
            &["first=evaluate(Calc.observe,s=@v/sample)"],
        );
        assert_eq!(result.status(), "partial");
        assert!(!result.answers[0].outputs.contains_key("value"));
        let pair = result.answers[0]
            .evidence
            .iter()
            .find(|r| {
                matches!(
                    &result.nodes[r.0].payload,
                    Some(Payload::CompletionPair { .. })
                )
            })
            .unwrap()
            .0;
        let Some(Payload::CompletionPair {
            first,
            second,
            first_result,
            second_result,
            ..
        }) = &result.nodes[pair].payload
        else {
            unreachable!()
        };
        for value in first.iter().chain(second) {
            assert_eq!(
                result.nodes[value.0].ty,
                NodeType::Value(Type::Fp("3".into()))
            );
        }
        assert_ne!(
            data_scalar_at(&result, first[0].0),
            data_scalar_at(&result, second[0].0)
        );
        assert_ne!(first_result, second_result);
        let root = result.answers[0].outputs["evaluation"].0;
        let seed = result.nodes[root].arguments[0];
        let third = result
            .cases
            .iter()
            .filter(|case| case.seed == seed)
            .nth(2)
            .unwrap()
            .values[0];
        for variant in 0..3 {
            completion_mutation(&result, pair, |nodes| {
                let Some(Payload::CompletionPair {
                    fields,
                    first,
                    second_result,
                    first_result,
                    ..
                }) = &mut nodes[pair].payload
                else {
                    unreachable!()
                };
                match variant {
                    0 => fields[0].field = Some("FiniteScalar.Sample.f".into()),
                    1 => {
                        first[0] = third;
                        nodes[pair].arguments[4] = third;
                    }
                    _ => {
                        *second_result = *first_result;
                        nodes[pair].arguments[3] = nodes[pair].arguments[2];
                    }
                }
            });
        }
    }
    #[test]
    fn fp_completion_coverage_stop_keeps_cases_without_unfinished_evidence() {
        fp_completion_phase_stop();
    }
    fn fp_completion_phase_stop() {
        use archsig_input::result::Signal;
        use std::{
            cell::{Cell, RefCell},
            rc::Rc,
        };
        let inputs = fp_completion_fixture(
            "view seed():Unit=unit; law required prior(s:Sample):false; view hole(s:Sample):Q=s.q; view current(s:Sample):Fp(2)=s.f-s.f;",
            true,
        );
        let asks = [
            "seed=evaluate(Calc.seed)",
            "prior=check(Calc.prior,s=@v/sample)",
            "hole=evaluate(Calc.hole,s=@v/sample)",
            "current=evaluate(Calc.current,s=@v/sample)",
            "later=evaluate(Calc.seed)",
        ];
        let quiet = quiet();
        let prepared = prepare_observed(inputs.clone(), &asks, &quiet).unwrap();
        let declaration = &prepared.inputs().law().declarations()["Calc.current"];
        let target = declaration.span;
        let body_id = match &declaration.signature {
            Signature::View { body, .. } | Signature::Law { body, .. } => *body,
            _ => unreachable!(),
        };
        let body_span = prepared.inputs().law().exprs()[body_id].span;
        let progress = Rc::new(RefCell::new(Vec::new()));
        let observed = progress.clone();
        let normal = evaluate_observed_with_validator(
            prepared,
            &quiet,
            |environment, graph, request, answer| {
                environment.validate_answer(graph, request, answer)?;
                if request.id == "hole" {
                    let observed = observed.clone();
                    data::observe_iterations(move |span, context, operation, index| {
                        if span == target
                            && context.request == 3
                            && context.case.is_none()
                            && operation == "completion_coverage"
                        {
                            observed.borrow_mut().push(index);
                        }
                    });
                }
                Ok(())
            },
        );
        data::clear_iteration_observer();
        let normal = normal.unwrap();
        assert_eq!(normal.status(), "partial", "{:?}", normal.issues);
        assert_eq!(normal.answers[1].status, Decision::Refuted);
        assert!(normal.answers[1].evidence.iter().any(|r| matches!(
            &normal.nodes[r.0].payload,
            Some(Payload::Counterexample { .. })
        )));
        assert_eq!(normal.answers[3].status, Decision::Established);
        assert_eq!(&*progress.borrow(), &[0][..]);
        let expected = Signal::Term;
        let armed = Rc::new(Cell::new(false));
        let probes = Rc::new(Cell::new(0));
        let frozen = Rc::new(Cell::new(None));
        let (arm, count, freeze) = (armed.clone(), probes.clone(), frozen.clone());
        let control = Control::new(move |checkpoint| {
            count.set(count.get() + 1);
            if arm.replace(false) {
                assert_eq!(checkpoint, Checkpoint::FiniteIteration);
                assert!(freeze.replace(Some(count.get())).is_none());
                Some(Signal::Term)
            } else {
                None
            }
        });
        let prepared = prepare_observed(inputs, &asks, &control).unwrap();
        let seen = Rc::new(RefCell::new(Vec::new()));
        let observed = seen.clone();
        let stopped = evaluate_observed_with_validator(
            prepared,
            &control,
            |environment, graph, request, answer| {
                environment.validate_answer(graph, request, answer)?;
                if request.id == "hole" {
                    let (observed, armed) = (observed.clone(), armed.clone());
                    data::observe_iterations(move |span, context, operation, index| {
                        if span == target
                            && context.request == 3
                            && context.case.is_none()
                            && operation == "completion_coverage"
                        {
                            observed.borrow_mut().push(index);
                            if index == 0 {
                                armed.set(true);
                            }
                        }
                    });
                }
                Ok(())
            },
        );
        data::clear_iteration_observer();
        let stopped = stopped.unwrap();
        assert_eq!(seen.borrow().last(), Some(&0));
        assert_eq!(control.stop_reason(), Some(expected));
        assert_eq!(stopped.status(), "interrupted", "{:?}", stopped.issues);
        let Json::Obj(ref normal_wire) = normal.wire() else {
            unreachable!()
        };
        let Json::Arr(normal_answers) = &normal_wire["answers"] else {
            unreachable!()
        };
        let Json::Obj(ref stopped_wire) = stopped.wire() else {
            unreachable!()
        };
        let Json::Arr(stopped_answers) = &stopped_wire["answers"] else {
            unreachable!()
        };
        assert_eq!(&stopped_answers[..3], &normal_answers[..3]);
        assert_eq!(stopped.answers[3].status, Decision::Undetermined);
        assert!(stopped.answers[3].outputs.is_empty());
        assert!(stopped.answers[3].evidence.is_empty());
        assert!(
            stopped.answers[3]
                .reasons
                .iter()
                .flat_map(|reason| &reason.missing)
                .any(|fact| fact.field.as_deref() == Some("FiniteScalar.Sample.f"))
        );
        assert_eq!(stopped.answers[4].status, Decision::Undetermined);
        assert!(stopped.answers[4].outputs.is_empty());
        for answer in &stopped.answers[3..] {
            let reason = answer
                .reasons
                .iter()
                .find(|r| matches!(&r.kind,ReasonKind::Stop(actual) if actual==&expected))
                .unwrap();
            let Json::Obj(ref wire) = reason.wire() else {
                unreachable!()
            };
            let Json::Obj(ref expected_wire) = expected.issue() else {
                unreachable!()
            };
            assert_eq!(wire.get("details"), expected_wire.get("details"));
        }
        let completed=stopped.nodes.iter().enumerate().filter(|(i,node)|stopped.contexts[*i].request==3 && stopped.contexts[*i].case.is_some() && stopped.contexts[*i].frame.is_none() && stopped.contexts[*i].iteration.is_none() && stopped.contexts[*i].instance.is_none()
            && matches!(&node.payload,Some(Payload::Evaluation {expression,..}) if matches!(&stopped.nodes[expression.0].payload,Some(Payload::Expression {location:Location::Law {span},..}) if *span==body_span))).count();
        assert_eq!(completed, 2);
        assert!(
            !stopped
                .nodes
                .iter()
                .enumerate()
                .any(|(i, node)| stopped.contexts[i].request == 3
                    && matches!(
                        &node.payload,
                        Some(Payload::FiniteExhaustion { .. } | Payload::CompletionPair { .. })
                    ))
        );
        rebuild_for_origin_and_support_recheck(&stopped, &stopped.nodes).unwrap();
        let before = probes.get();
        assert_eq!(probes.get(), before);
    }
    fn completion_private_example(body: &str, asks: &[&str]) -> ObservedEvaluation {
        let result =
            evaluate_observed_bytes(numeric_recheck_fixture(&["p"], body), asks, &quiet()).unwrap();
        assert_ne!(result.status(), "error", "{:?}", result.issues);
        rebuild_for_origin_and_support_recheck(&result, &result.nodes).unwrap();
        result
    }
    // 改竄の代表1件。対象nodeまでのprefixを書き換え、核が拒否することだけを見る。
    // 改竄前のnodeは評価中の自己検査(push前の validate と回答の validate_answer)を通っている。
    fn rejects_mutated_prefix(
        result: &ObservedEvaluation,
        target: usize,
        change: impl FnOnce(&mut [Node]),
    ) {
        let mut prefix = result.nodes[..=target].to_vec();
        change(&mut prefix);
        rejects_named_prefix(result, &prefix);
    }
    fn completion_mutation(
        result: &ObservedEvaluation,
        target: usize,
        change: impl Fn(&mut [Node]),
    ) {
        rebuild_for_origin_and_support_recheck(result, &result.nodes[..=target]).unwrap();
        let mut prefix = result.nodes[..=target].to_vec();
        change(&mut prefix);
        assert_ne!(
            prefix.as_slice(),
            &result.nodes[..=target],
            "mutation must change a claim"
        );
        rejects_named_prefix(result, &prefix);
        let mut full = result.nodes.clone();
        change(&mut full);
        rejects_named_prefix(result, &full);
    }
    #[test]
    fn conditional_transform_preserves_operand_scope_and_rejects_reordering() {
        let result = completion_private_example(
            "view enabled():Bool=exists x:Sample . false; law required guarded() when enabled(): forall y:Sample . true;",
            &["c=check(Calc.guarded)"],
        );
        assert_eq!(result.answers[0].status, Decision::Established);
        let root = result.answers[0].outputs["evaluation"];
        let Some(Payload::Evaluation { applicability, .. }) = &result.nodes[root.0].payload else {
            panic!("conditional Law evaluation");
        };
        assert_eq!(*applicability, "not_applicable");
        let conjunction = result
            .nodes
            .iter()
            .position(|node| {
                matches!(
                    &node.payload,
                    Some(Payload::Transform {
                        operation: TransformOp::And,
                        ..
                    })
                )
            })
            .expect("conditional conjunction");
        let names = |node: &Node| {
            node.scope
                .quantifiers
                .iter()
                .map(|q| q.name.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(names(&result.nodes[conjunction]), ["x", "y"]);
        let instance = result
            .nodes
            .iter()
            .find(|node| matches!(&node.payload, Some(Payload::LawInstance { .. })))
            .expect("Law instance");
        assert_eq!(names(instance), ["y", "x"]);
        recheck_mutation(&result, |nodes| {
            nodes[conjunction].scope.quantifiers.swap(0, 1);
        });
        recheck_mutation(&result, |nodes| {
            nodes[conjunction].scope.quantifiers.pop();
        });
    }

    #[test]
    fn bool_completion_rechecks_aggregate_applicability() {
        for (body, expected) in [
            (
                "law required guarded(s:Sample) when false: s.p;",
                "not_applicable",
            ),
            (
                "law required guarded(s:Sample) when true: s.p;",
                "applicable",
            ),
            (
                "law required guarded(s:Sample) when s.p: true;",
                "undetermined",
            ),
        ] {
            let result = completion_private_example(body, &["c=check(Calc.guarded,s=@v/sample)"]);
            let root = result.answers[0].outputs["evaluation"].0;
            let Some(Payload::Evaluation { applicability, .. }) = &result.nodes[root].payload
            else {
                panic!("completion evaluation");
            };
            assert_eq!(*applicability, expected);
            for forged in ["applicable", "not_applicable", "undetermined"] {
                if forged == expected {
                    continue;
                }
                completion_mutation(&result, root, |nodes| {
                    let Some(Payload::Evaluation { applicability, .. }) = &mut nodes[root].payload
                    else {
                        unreachable!();
                    };
                    *applicability = forged;
                });
            }
        }
    }
    #[test]
    fn bool_completion_domains_recheck_slots_assignments_and_sources() {
        let result = completion_private_example(
            "view stable(s:Sample):Bool=s.p or not s.p;",
            &["first=evaluate(Calc.stable,s=@v/sample)"],
        );
        assert_eq!(result.status(), "complete");
        assert_eq!(result.answers[0].status, Decision::Established);
        let domain = result.nodes[result.answers[0].outputs["evaluation"].0].arguments[1].0;
        let seed = result.nodes[domain].arguments[0].0;
        for variant in 0..4 {
            completion_mutation(&result, domain, |nodes| match variant {
                0 => {
                    let Some(Payload::Domain { ty, .. }) = &mut nodes[domain].payload else {
                        unreachable!()
                    };
                    *ty = Type::Unit;
                }
                1 => {
                    let Some(Payload::Domain { elements, .. }) = &mut nodes[domain].payload else {
                        unreachable!()
                    };
                    elements.pop();
                    nodes[domain].arguments.pop();
                }
                2 => {
                    let Some(Payload::Domain { elements, .. }) = &mut nodes[domain].payload else {
                        unreachable!()
                    };
                    elements[1] = elements[0];
                    nodes[domain].arguments[2] = nodes[domain].arguments[1];
                }
                _ => {
                    let Some(Payload::CompletionSeed { fields, .. }) = &mut nodes[seed].payload
                    else {
                        unreachable!()
                    };
                    fields[0].field = Some("Numeric.Sample.q".into());
                }
            });
        }
        let law = result.prepared.inputs().sources().law().bytes();
        let fields:Vec<_>=result.nodes.iter().enumerate().filter_map(|(i,node)| {
            (result.contexts[i].case.is_some() && node.arguments.len()==3
                && matches!(&node.rule, Rule::Input {kind:"law",location:Location::Law {span}} | Rule::FieldValue {kind:"law",location:Some(Location::Law {span})} if &law[span.0..span.1]==b"s.p")
                && matches!(node.scalar_payload(),Some(Scalar::Bool(_))))
                .then_some(i)
        }).collect();
        assert_eq!(fields.len(), 4);
        for &field in &fields {
            assert!(checked_field_inputs(&result, field).3.is_some());
        }
        let projection = checked_field_inputs(&result, fields[0]).3.unwrap().0;
        completion_mutation(&result, projection, |nodes| {
            let Some(value) = nodes[projection].scalar_payload_mut() else {
                unreachable!()
            };
            let Scalar::Bool(value) = value else {
                unreachable!()
            };
            *value = !*value;
        });
        let source = checked_field_inputs(&result, fields[0]).0.0;
        completion_mutation(&result, source, |nodes| {
            let Some(Payload::Expression { bindings, .. }) = &mut nodes[source].payload else {
                unreachable!()
            };
            bindings[0].name = "foreign".into();
        });
    }
    #[test]
    fn bool_completion_whole_law_families_recheck_case_coverage() {
        let result = completion_private_example(
            "law required related(s:Sample,b:Bool):b=s.p;",
            &["related=check(Calc.related,s=@v/sample)"],
        );
        assert_eq!(result.status(), "complete");
        assert_eq!(result.answers[0].status, Decision::Refuted);
        let proof = result.answers[0].evidence[0].0;
        let Some(Payload::FiniteExhaustion {
            instances, checked, ..
        }) = &result.nodes[proof].payload
        else {
            panic!("all-false case coverage")
        };
        assert_eq!(*checked, 2);
        assert_eq!(instances.len(), 2);
        let aggregate = &result.nodes[result.answers[0].outputs["evaluation"].0];
        for (index, reason) in aggregate.reasons.iter().enumerate() {
            assert!(
                aggregate.reasons[..index]
                    .iter()
                    .all(|old| old.wire() != reason.wire())
            );
        }
        for case in instances {
            assert_eq!(result.nodes[case.0].ty, NodeType::Evaluation(Type::Bool));
            assert!(
                matches!(&result.nodes[case.0].payload,Some(Payload::Evaluation {value:Some(v),..}) if data_scalar_at(&result,v.0)==&Scalar::Bool(false))
            );
            let context = result.contexts[case.0];
            assert!(
                result
                    .nodes
                    .iter()
                    .enumerate()
                    .any(|(i, node)| result.contexts[i].case == context.case
                        && matches!(&node.payload, Some(Payload::Counterexample { .. })))
            );
        }
        for case in instances {
            for reason in &result.nodes[case.0].reasons {
                assert!(
                    aggregate
                        .reasons
                        .iter()
                        .any(|retained| retained.wire() == reason.wire())
                );
            }
        }
        for variant in 0..3 {
            completion_mutation(&result, proof, |nodes| {
                let Some(Payload::FiniteExhaustion {
                    checked, instances, ..
                }) = &mut nodes[proof].payload
                else {
                    unreachable!()
                };
                match variant {
                    0 => *checked += 1,
                    1 => {
                        instances[1] = instances[0];
                        nodes[proof].arguments[3] = nodes[proof].arguments[2];
                    }
                    _ => {
                        instances.pop();
                        nodes[proof].arguments.pop();
                    }
                }
            });
        }
    }
    #[test]
    fn bool_completion_actual_coverage_stop_keeps_prefixes() {
        bool_completion_actual_phase_stop();
    }
    fn bool_completion_actual_phase_stop() {
        use archsig_input::result::Signal;
        use std::{
            cell::{Cell, RefCell},
            rc::Rc,
        };
        let body = "view seed():Unit=unit; law required prior(s:Sample):s.f=0; view hole(s:Sample):Q=s.q; view current(s:Sample):Bool=s.p or not s.p;";
        let asks = [
            "seed=evaluate(Calc.seed)",
            "prior=check(Calc.prior,s=@v/sample)",
            "hole=evaluate(Calc.hole,s=@v/sample)",
            "current=evaluate(Calc.current,s=@v/sample)",
            "later=evaluate(Calc.seed)",
        ];
        {
            let inputs = numeric_recheck_fixture(&["p", "q"], body);
            let quiet = quiet();
            let prepared = prepare_observed(inputs.clone(), &asks, &quiet).unwrap();
            let target = prepared.inputs().law().declarations()["Calc.current"].span;
            let Signature::View {
                body: current_body, ..
            } = &prepared.inputs().law().declarations()["Calc.current"].signature
            else {
                unreachable!()
            };
            let body_span = prepared.inputs().law().exprs()[*current_body].span;
            let progress = Rc::new(RefCell::new(Vec::new()));
            let observed = progress.clone();
            let normal = evaluate_observed_with_validator(
                prepared,
                &quiet,
                |environment, graph, request, answer| {
                    environment.validate_answer(graph, request, answer)?;
                    if request.id == "hole" {
                        let observed = observed.clone();
                        data::observe_iterations(move |span, context, operation, index| {
                            if span == target
                                && context.request == 3
                                && context.case.is_none()
                                && operation == "completion_coverage"
                            {
                                observed.borrow_mut().push(index);
                            }
                        });
                    }
                    Ok(())
                },
            );
            data::clear_iteration_observer();
            let normal = normal.unwrap();
            assert_eq!(normal.status(), "partial", "{:?}", normal.issues);
            assert_eq!(normal.answers[1].status, Decision::Refuted);
            assert_eq!(normal.answers[3].status, Decision::Established);
            assert_eq!(&*progress.borrow(), &[0][..]);
            let expected = Signal::Term;
            let armed = Rc::new(Cell::new(false));
            let probes = Rc::new(Cell::new(0));
            let frozen = Rc::new(Cell::new(None));
            let (arm, count, freeze) = (armed.clone(), probes.clone(), frozen.clone());
            let control = Control::new(move |checkpoint| {
                count.set(count.get() + 1);
                if arm.replace(false) {
                    assert_eq!(checkpoint, Checkpoint::FiniteIteration);
                    assert!(freeze.replace(Some(count.get())).is_none());
                    Some(Signal::Term)
                } else {
                    None
                }
            });
            let prepared = prepare_observed(inputs, &asks, &control).unwrap();
            let seen = Rc::new(RefCell::new(Vec::new()));
            let observed = seen.clone();
            let stopped = evaluate_observed_with_validator(
                prepared,
                &control,
                |environment, graph, request, answer| {
                    environment.validate_answer(graph, request, answer)?;
                    if request.id == "hole" {
                        let (observed, armed) = (observed.clone(), armed.clone());
                        data::observe_iterations(move |span, context, operation, index| {
                            if span == target
                                && context.request == 3
                                && context.case.is_none()
                                && operation == "completion_coverage"
                            {
                                observed.borrow_mut().push(index);
                                if index == 0 {
                                    armed.set(true);
                                }
                            }
                        });
                    }
                    Ok(())
                },
            );
            data::clear_iteration_observer();
            let stopped = stopped.unwrap();
            assert_eq!(seen.borrow().last(), Some(&0));
            assert_eq!(control.stop_reason(), Some(expected));
            assert_eq!(stopped.status(), "interrupted", "{:?}", stopped.issues);
            let Json::Obj(ref normal_wire) = normal.wire() else {
                unreachable!()
            };
            let Json::Arr(normal_answers) = &normal_wire["answers"] else {
                unreachable!()
            };
            let Json::Obj(ref stopped_wire) = stopped.wire() else {
                unreachable!()
            };
            let Json::Arr(stopped_answers) = &stopped_wire["answers"] else {
                unreachable!()
            };
            assert_eq!(&stopped_answers[..3], &normal_answers[..3]);
            for answer in &stopped.answers[3..] {
                assert!(answer.outputs.is_empty());
                assert!(answer.evidence.is_empty());
                let reason = answer
                    .reasons
                    .iter()
                    .find(|r| matches!(&r.kind,ReasonKind::Stop(actual) if actual==&expected))
                    .unwrap();
                let Json::Obj(ref rw) = reason.wire() else {
                    unreachable!()
                };
                let Json::Obj(ref ew) = expected.issue() else {
                    unreachable!()
                };
                assert_eq!(rw.get("details"), ew.get("details"));
            }
            assert!(
                stopped.answers[3]
                    .reasons
                    .iter()
                    .flat_map(|r| &r.missing)
                    .any(|f| f.field.as_deref() == Some("Numeric.Sample.p"))
            );
            let completed=stopped.nodes.iter().enumerate().filter(|(i,node)| {
                stopped.contexts[*i].request==3 && stopped.contexts[*i].case.is_some()
                    && matches!(&node.payload,Some(Payload::Evaluation {expression,..})
                        if matches!(&stopped.nodes[expression.0].payload,Some(Payload::Expression {location:Location::Law {span},..}) if *span==body_span))
            }).count();
            assert_eq!(completed, 2);
            assert!(
                !stopped
                    .nodes
                    .iter()
                    .enumerate()
                    .any(|(i, n)| stopped.contexts[i].request == 3
                        && matches!(
                            &n.payload,
                            Some(Payload::FiniteExhaustion { .. } | Payload::CompletionPair { .. })
                        ))
            );
            rebuild_for_origin_and_support_recheck(&stopped, &stopped.nodes).unwrap();
            let before = probes.get();
            assert_eq!(probes.get(), before);
        }
    }
    fn quantifier_actual_phases_preserve_stops() {
        use archsig_input::result::Signal;
        use std::{
            cell::{Cell, RefCell},
            rc::Rc,
        };
        // 停止位置の代表: 候補列挙の途中と、再検査の途中。
        let phases = vec![("ref_roster", "full"), ("ref_recheck", "full")];
        let phases_first = phases[0].0;
        for (operation, view) in phases {
            let sources = plain_ref_fixture();
            let current = format!("current=evaluate(Calc.{view})");
            let asks = [
                "seed=evaluate(Calc.later)",
                "prior=check(Calc.called)",
                "hole=evaluate(Calc.observe,s=@v/item)",
                current.as_str(),
                "later=evaluate(Calc.later)",
            ];
            let normal_control = quiet();
            let prepared = prepare_observed(sources.clone(), &asks, &normal_control).unwrap();
            let Signature::View { body, .. } =
                &prepared.inputs().law().declarations()[&format!("Calc.{view}")].signature
            else {
                unreachable!()
            };
            let target = prepared.inputs().law().exprs()[*body].span;
            let context = super::super::call::Context {
                request: 3,
                frame: None,
                iteration: None,
                instance: None,
                case: None,
            };
            let progress = Rc::new(RefCell::new(Vec::new()));
            let progress_clone = progress.clone();
            let normal = evaluate_observed_with_validator(
                prepared,
                &normal_control,
                |environment, graph, request, answer| {
                    environment.validate_answer(graph, request, answer)?;
                    if request.id == "hole" {
                        let progress = progress_clone.clone();
                        data::observe_iterations(move |span, actual, phase, index| {
                            if span == target && actual == context && phase == operation {
                                progress.borrow_mut().push(index);
                            }
                        });
                    }
                    Ok(())
                },
            );
            data::clear_iteration_observer();
            let normal = normal.unwrap();
            assert_eq!(normal.status(), "partial", "{:?}", normal.issues);
            assert_eq!(normal.answers[1].status, Decision::Refuted);
            assert_eq!(normal.answers[3].status, Decision::Established);
            let progress = progress.borrow();
            match operation {
                "ref_roster" => assert_eq!(&*progress, &[0, 1, 2]),
                "ref_recheck" => {
                    assert!(progress.starts_with(&[0, 1]));
                    assert!(progress.iter().all(|index| *index < 2));
                }
                _ => unreachable!(),
            }
            let Json::Obj(ref normal_wire) = normal.wire() else {
                unreachable!()
            };
            let Json::Arr(normal_answers) = &normal_wire["answers"] else {
                unreachable!()
            };
            let expected = Signal::Term;
            let armed = Rc::new(Cell::new(false));
            let probes = Rc::new(Cell::new(0));
            let frozen = Rc::new(Cell::new(None));
            let (arm, count, freeze) = (armed.clone(), probes.clone(), frozen.clone());
            let control = Control::new(move |checkpoint| {
                count.set(count.get() + 1);
                if arm.replace(false) {
                    assert_eq!(checkpoint, Checkpoint::FiniteIteration);
                    assert!(freeze.replace(Some(count.get())).is_none());
                    Some(Signal::Term)
                } else {
                    None
                }
            });
            let prepared = prepare_observed(sources, &asks, &control).unwrap();
            let seen = Rc::new(RefCell::new(Vec::new()));
            let observed = seen.clone();
            let stopped = evaluate_observed_with_validator(
                prepared,
                &control,
                |environment, graph, request, answer| {
                    environment.validate_answer(graph, request, answer)?;
                    if request.id == "hole" {
                        let (observed, armed) = (observed.clone(), armed.clone());
                        data::observe_iterations(move |span, actual, phase, index| {
                            if span == target && actual == context && phase == operation {
                                observed.borrow_mut().push(index);
                                if index == 1 {
                                    armed.set(true);
                                }
                            }
                        });
                    }
                    Ok(())
                },
            );
            data::clear_iteration_observer();
            let stopped = stopped.unwrap();
            assert_eq!(&*seen.borrow(), &[0, 1]);
            assert_eq!(stopped.status(), "interrupted", "{:?}", stopped.issues);
            assert_eq!(control.stop_reason(), Some(expected));
            let Json::Obj(ref wire) = stopped.wire() else {
                unreachable!()
            };
            let Json::Arr(answers) = &wire["answers"] else {
                unreachable!()
            };
            assert_eq!(&answers[..3], &normal_answers[..3]);
            assert!(
                !stopped
                    .nodes
                    .iter()
                    .enumerate()
                    .any(|(index, node)| stopped.contexts[index].request == 3
                        && node.ty == NodeType::Domain)
            );
            for answer in &stopped.answers[3..] {
                assert_eq!(answer.status, Decision::Undetermined);
                assert!(answer.outputs.is_empty());
                assert!(answer.reasons.iter().any(
                    |reason| matches!(&reason.kind,ReasonKind::Stop(actual) if actual==&expected)
                ));
                let Json::Obj(ref expected_wire) = expected.issue() else {
                    unreachable!()
                };
                let reason=answer.reasons.iter().find(|reason|matches!(&reason.kind,ReasonKind::Stop(actual) if actual==&expected)).unwrap();
                let Json::Obj(ref reason_wire) = reason.wire() else {
                    unreachable!()
                };
                assert_eq!(reason_wire.get("details"), expected_wire.get("details"));
            }
            assert!(
                !stopped
                    .nodes
                    .iter()
                    .enumerate()
                    .any(|(index, node)| stopped.contexts[index].request == 3
                        && matches!(&node.payload, Some(Payload::FiniteExhaustion { .. })))
            );
            if operation == phases_first {
                rebuild_for_origin_and_support_recheck(&stopped, &stopped.nodes).unwrap();
            }
            let before = probes.get();
            assert_eq!(probes.get(), before);
        }
    }
}

#[cfg(test)]
mod internal_error_location_tests {
    use super::{Failure, ValidationFailure};

    #[test]
    fn validation_to_evaluation_preserves_the_original_error_location() {
        let line = line!() + 1;
        let error = internal!("元の内部エラー");
        let location = error.location();
        assert_eq!(location.file(), file!());
        assert_eq!(location.line(), line);
        let failure = Failure::from(ValidationFailure::from(error));
        assert_eq!(format!("{failure:?}"), "Internal(\"元の内部エラー\")");
        let Failure::Internal(error) = failure else {
            panic!("内部エラーが別の失敗になった")
        };
        assert_eq!(error.location(), location);
        assert_eq!(error.message(), "元の内部エラー");
    }
}

impl Evaluator<'_, '_> {
    /// 所有だけを既存metadataへ寄せる。Scope/認証/保持時点は変えない。
    fn reuse_scope_if_exact(&self, scope: &mut Scope) {
        if !scope.reuse_if_exact(&self.retained_scope) {
            scope.reuse_if_exact(&self.base);
        }
    }
    /// 検査済み入力と実子からだけ構成し、内部生成をraw再検査へ戻さない。
    fn prepare_static_source(
        &mut self,
        span: (usize, usize),
        ty: Type,
    ) -> Result<SourceHandle, Failure> {
        let mut node =
            self.environment
                .ordinary_source_at(self.graph, span, &ty, &self.bindings)?;
        self.reuse_scope_if_exact(&mut node.scope);
        let scope = node.scope.clone();
        let retained = &mut self.retained_scope;
        let cache = &mut self.sources;
        let mut result = None;
        self.graph.push_with_metadata(node, |expression| {
            retained.merge(&scope);
            let source = SourceHandle {
                expression,
                scope,
                known_value: None,
                missing: None,
                condition_failed: false,
                condition_pending: false,
            };
            cache.insert(span, source.clone());
            result = Some(source);
        })?;
        #[cfg(test)]
        data::observe_actual(span, self.graph.active, "ordinary_source", 0);
        result.ok_or_else(|| Failure::Internal(internal!("静的Source commit結果無し")))
    }
    fn eval_ordinary(&mut self, id: ExprId) -> Result<Evaluated, Failure> {
        let law = self.environment.indexes.inputs.law();
        let span = law.exprs()[id].span;
        let ty = law
            .expr_type(id)
            .ok_or(internal!("通常式の元型無し"))?
            .clone();
        let expression = self.prepare_static_source(span, ty.clone())?.expression;
        let syntax = self.environment.indexes.inputs.law().exprs()[id]
            .kind
            .clone();
        let ids = self
            .environment
            .ordinary_children(self.graph, id)?
            .ok_or_else(|| Failure::Internal(internal!("通常式の対象が変わった")))?;
        let children = if let ExprKind::Let { name, .. } = &syntax {
            let rhs = self.eval(ids[0])?;
            if self
                .lexical
                .insert(name.name.clone(), rhs.clone())
                .is_some()
            {
                return Err(Failure::Internal(internal!("let の名前が重複する")));
            }
            let body = self.eval(ids[1]);
            self.lexical.remove(&name.name);
            vec![rhs, body?]
        } else {
            let mut children = Vec::new();
            for id in ids {
                children.push(self.eval(id)?);
            }
            children
        };
        let refs = children
            .iter()
            .map(|child| child.evaluation)
            .collect::<Vec<_>>();
        // Value access is lazy: Let does not consume its discarded RHS Scalar,
        // which may be a native construction without an ordinary Scalar view.
        let plan = self.environment.ordinary_plan_with_values(
            self.graph,
            expression,
            &refs,
            self.graph.nodes.len(),
            |index| children[index].scalar(self.graph),
        )?;
        if plan.legacy {
            // Only the parent needs the old unknown/domain-condition semantics.
            // Children above remain the actual already evaluated producers.
            self.sources.remove(&span);
            self.source(span, ty.clone())?;
            let call = matches!(&syntax, ExprKind::Call { .. });
            let value = match syntax {
                ExprKind::Binary { op, lhs, .. } => {
                    let input_ty = self
                        .environment
                        .indexes
                        .inputs
                        .law()
                        .expr_type(lhs)
                        .ok_or(internal!("比較の元型無し"))?
                        .clone();
                    let mut children = children.into_iter();
                    self.binary_from_evaluated(
                        op,
                        &input_ty,
                        span,
                        ty,
                        children.next().unwrap(),
                        children.next().unwrap(),
                    )
                }
                ExprKind::Call { .. } => self.composite_from_evaluated(id, span, ty, children),
                _ => Err(Failure::Internal(internal!("通常式の予期しないfallback"))),
            }?;
            // This branch returns early from eval(), so it owns the same
            // completed-root registration and post checkpoint as eval_inner.
            self.completed.insert(id, value.clone());
            #[cfg(test)]
            {
                if call {
                    data::observe_actual(span, self.graph.active, "call_evaluation_complete", 0);
                }
                data::observe_actual(span, self.graph.active, "ordinary_fallback_evaluation", 0);
            }
            #[cfg(not(test))]
            let _ = call;
            self.tick(Checkpoint::Expression)?;
            return Ok(value);
        }
        self.commit_ordinary_plan(Some(id), span, expression, children, plan)
    }
    fn commit_ordinary(
        &mut self,
        id: Option<ExprId>,
        span: (usize, usize),
        expression: NodeRef,
        children: Vec<Evaluated>,
    ) -> Result<Evaluated, Failure> {
        let refs: Vec<_> = children.iter().map(|child| child.evaluation).collect();
        // Value access is lazy: Let does not consume its discarded RHS Scalar,
        // which may be a native construction without an ordinary Scalar view.
        let plan = self.environment.ordinary_plan_with_values(
            self.graph,
            expression,
            &refs,
            self.graph.nodes.len(),
            |index| children[index].scalar(self.graph),
        )?;
        self.commit_ordinary_plan(id, span, expression, children, plan)
    }
    fn commit_ordinary_plan(
        &mut self,
        id: Option<ExprId>,
        span: (usize, usize),
        expression: NodeRef,
        children: Vec<Evaluated>,
        mut plan: super::environment::OrdinaryPlan,
    ) -> Result<Evaluated, Failure> {
        self.reuse_scope_if_exact(&mut plan.scope);
        self.reuse_scope_if_exact(&mut plan.scalar_scope);
        let refs = children
            .iter()
            .map(|child| child.evaluation)
            .collect::<Vec<_>>();
        // post停止でも完成済みScalarのScopeだけを保持する。未完成Evalを公開しない。
        #[cfg(test)]
        let context = self.graph.active;
        let value = if let Some(value) = plan.value.reused() {
            Some(value)
        } else if let Some(node) = self
            .environment
            .ordinary_value_node(expression, &refs, &plan)
        {
            let scope = node.scope.clone();
            let retained = &mut self.retained_scope;
            Some(self.graph.push_with_metadata(node, |_| {
                retained.merge(&scope);
                #[cfg(test)]
                data::observe_actual(span, context, "ordinary_scalar", 0);
            })?)
        } else {
            None
        };
        let node = self
            .environment
            .ordinary_evaluation_node(self.graph, expression, &refs, value, &plan)?;
        let retained = &mut self.retained_scope;
        let registry = &mut self.reasons;
        let completed = &mut self.completed;
        let result = &mut None;
        let runtime_value = RuntimeValue::from_recorded(self.graph, value)?;
        self.graph.push_with_metadata(node, |evaluation| {
            let evaluated = Evaluated {
                expression,
                evaluation,
                runtime_value,
                scope: plan.scope,
                support: plan.support,
                reasons: plan.reasons,
                comparison: plan.comparison,
                residual: None,
            };
            retained.merge(&evaluated.scope);
            registry.extend(evaluated.reasons.iter().cloned());
            if let Some(id) = id {
                completed.insert(id, evaluated.clone());
            }
            #[cfg(test)]
            data::observe_actual(span, context, "ordinary_evaluation", 0);
            *result = Some(evaluated);
        })?;
        self.tick(Checkpoint::Expression)?;
        result
            .take()
            .ok_or_else(|| Failure::Internal(internal!("通常評価のcommit結果がない")))
    }
}
