//! `archsig.law/2` 内の SHIGURE 宣言群の静的検査（名前・型・参照・素数・意味 Law 保護）。

use super::ast_phase3::{RawMemberCoordValue, ShigureMemberCoordValue};
pub(super) use super::check_comparison::check_comparison;
pub(super) use super::check_diagram::check_diagram;
use super::check_ext_common::check_scalar_lit;
pub(super) use super::check_path::check_path;
pub(super) use super::check_presentation::check_presentation;
pub(super) use super::check_presentation::{resolve_observed_field, resolve_observed_subject_ref};
pub(super) use super::check_relations::{check_change_spec, check_eval_condition, check_task};
pub(super) use super::check_transfer::check_transfer;
use super::*;
use crate::law::ast::{QName, Span};
use crate::law::check::{Checker, check_decl_name, duplicate, full, reference};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::issue::{Code, Issue};
use archsig_common::json::InputError;
use archsig_common::prime::is_prime_controlled;
use num_bigint::BigUint;
use std::collections::{HashMap, HashSet};

const RED_ZONE: usize = 128 * 1024;
const STACK_STEP: usize = 4 * 1024 * 1024;

pub(super) type CResult<T, E> = Result<T, E>;

/// 座標値 (`RawMemberCoordValue`) 検証に必要な読み取り文脈。
pub(super) struct CoordCheckCtx<'a, 'c, E: InputError> {
    pub(super) coeff_domain: &'a ShigureCoeffDomain,
    pub(super) r_idx: usize,
    pub(super) checker: &'a Checker<'c, E>,
    pub(super) control: &'a Control,
}

/// Reading 内の各 SHIGURE 宣言検査で共有する静的検査文脈。
pub(super) struct ShigureDeclCtx<'a, 'c, E: InputError> {
    pub(super) r_idx: usize,
    pub(super) reading_name: &'a str,
    pub(super) checker: &'a Checker<'c, E>,
    pub(super) index: &'a HashMap<String, (DeclCategory, Span, usize)>,
    pub(super) decls: &'a CheckedShigureDecls,
    pub(super) edges: &'a mut Vec<(usize, usize, Span)>,
    pub(super) control: &'a Control,
}

impl<'a, 'c, E: InputError> ShigureDeclCtx<'a, 'c, E> {
    pub(super) fn full_name(&self, short: &str) -> String {
        full(self.reading_name, &[short])
    }

    pub(super) fn resolve_ref(
        &mut self,
        qname: &QName,
        expected: DeclCategory,
    ) -> CResult<String, E> {
        resolve_shigure_ref(
            qname,
            expected,
            self.r_idx,
            self.reading_name,
            self.checker,
            self.index,
            self.edges,
        )
    }
}

pub(super) fn check_member_coord_value<E: InputError>(
    raw: &RawMemberCoordValue,
    ctx: &CoordCheckCtx<'_, '_, E>,
    span: Span,
) -> CResult<ShigureMemberCoordValue, E> {
    match raw {
        RawMemberCoordValue::Literal(lit) => {
            check_scalar_lit(lit, ctx.coeff_domain, span, ctx.control)?;
            Ok(ShigureMemberCoordValue::Literal(lit.clone()))
        }
        RawMemberCoordValue::ObservedField { field, span: fspan } => {
            let ShigureCoordBinding::ObservedField {
                entity,
                field: field_full,
                span: resolved_span,
            } = resolve_observed_field(
                field,
                *fspan,
                ctx.coeff_domain,
                &ctx.checker.imports[ctx.r_idx],
                ctx.checker.definitions,
            )?
            else {
                return Err(Box::new(Issue::law(
                    Code::Type,
                    *fspan,
                    "observed binding could not be resolved",
                ))
                .into());
            };
            Ok(ShigureMemberCoordValue::ObservedField {
                entity,
                field: field_full,
                span: resolved_span,
            })
        }
        RawMemberCoordValue::ObservedSubjectField {
            snapshot,
            subject,
            field,
            span: fspan,
        } => {
            let resolved = resolve_observed_subject_ref(
                snapshot,
                subject,
                field,
                *fspan,
                Some(ctx.coeff_domain),
                &ctx.checker.imports[ctx.r_idx],
                ctx.checker.definitions,
            )?;
            Ok(ShigureMemberCoordValue::ObservedSubjectField(resolved))
        }
        RawMemberCoordValue::Missing(_) => Ok(ShigureMemberCoordValue::Missing),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum DeclCategory {
    Presentation,
    Comparison,
    ChangeSpec,
    EvalCondition,
    Task,
    Diagram,
    Path,
    Transfer,
    Family,
    Robustness,
    Chevalley,
    Observations,
    Lift,
    Artin,
    Diagnostics,
    Atlas,
    Occurrence,
    Partial,
    Revision,
    Multisource,
    RepairObs,
    MigrationPlan,
    Visibility,
    SafeScheme,
    MultiLift,
    OpenRepair,
    HankelRealization,
    IntegerObstruction,
}

/// 既存の `Checker` 状態（reading・alias・vocabulary import・通常宣言名）を使って
/// 全 reading 内の SHIGURE 宣言を検査し、`CheckedShigureDecls` を構成する。
pub(crate) fn check_shigure_decls<E: InputError>(
    checker: &mut Checker<'_, E>,
    control: &Control,
) -> CResult<CheckedShigureDecls, E> {
    let readings = checker.ast.clone();
    let mut index: HashMap<String, (DeclCategory, Span, usize)> = HashMap::new();
    let mut shigure_edges: Vec<(usize, usize, Span)> = Vec::new();

    // Pass 1: 名前の一意性確認（組込み演算名・alias・原始定義 FQN・通常宣言・SHIGURE 宣言相互の衝突を拒否）
    for (r_idx, r) in readings.iter().enumerate() {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        for d in &r.shigure_decls {
            E::checkpoint(control, Checkpoint::LawSemantics)?;
            check_decl_name::<E>(d.name())?;
            if checker.aliases[r_idx].contains_key(&d.name().name) {
                return duplicate(
                    d.name().span,
                    format!(
                        "SHIGURE declaration `{}` conflicts with `use` alias in reading `{}`",
                        d.name().name,
                        r.name.name
                    ),
                );
            }
            let name = full(&r.name.name, &[&d.name().name]);
            if checker.primitive_identifier_exists(&name)? {
                return duplicate(
                    d.name().span,
                    format!("fully qualified name `{name}` conflicts with a primitive definition"),
                );
            }
            if checker.decl_index.contains_key(&name) || index.contains_key(&name) {
                return duplicate(d.name().span, format!("duplicate declaration `{name}`"));
            }
            let cat = match d {
                ShigureDeclAst::Presentation(_) => DeclCategory::Presentation,
                ShigureDeclAst::Comparison(_) => DeclCategory::Comparison,
                ShigureDeclAst::ChangeSpec(_) => DeclCategory::ChangeSpec,
                ShigureDeclAst::EvalCondition(_) => DeclCategory::EvalCondition,
                ShigureDeclAst::Task(_) => DeclCategory::Task,
                ShigureDeclAst::Diagram(_) => DeclCategory::Diagram,
                ShigureDeclAst::Path(_) => DeclCategory::Path,
                ShigureDeclAst::Transfer(_) => DeclCategory::Transfer,
                ShigureDeclAst::Family(_) => DeclCategory::Family,
                ShigureDeclAst::Robustness(_) => DeclCategory::Robustness,
                ShigureDeclAst::Chevalley(_) => DeclCategory::Chevalley,
                ShigureDeclAst::Observations(_) => DeclCategory::Observations,
                ShigureDeclAst::Lift(_) => DeclCategory::Lift,
                ShigureDeclAst::Artin(_) => DeclCategory::Artin,
                ShigureDeclAst::Diagnostics(_) => DeclCategory::Diagnostics,
                ShigureDeclAst::Atlas(_) => DeclCategory::Atlas,
                ShigureDeclAst::Occurrence(_) => DeclCategory::Occurrence,
                ShigureDeclAst::Partial(_) => DeclCategory::Partial,
                ShigureDeclAst::Revision(_) => DeclCategory::Revision,
                ShigureDeclAst::Multisource(_) => DeclCategory::Multisource,
                ShigureDeclAst::RepairObs(_) => DeclCategory::RepairObs,
                ShigureDeclAst::MigrationPlan(_) => DeclCategory::MigrationPlan,
                ShigureDeclAst::Visibility(_) => DeclCategory::Visibility,
                ShigureDeclAst::SafeScheme(_) => DeclCategory::SafeScheme,
                ShigureDeclAst::MultiLift(_) => DeclCategory::MultiLift,
                ShigureDeclAst::OpenRepair(_) => DeclCategory::OpenRepair,
                ShigureDeclAst::HankelRealization(_) => DeclCategory::HankelRealization,
                ShigureDeclAst::IntegerObstruction(_) => DeclCategory::IntegerObstruction,
            };
            index.insert(name, (cat, d.span(), r_idx));
        }
    }

    if index.is_empty() {
        return Ok(CheckedShigureDecls::default());
    }

    let mut out = CheckedShigureDecls::default();

    // Pass 2: presentations
    for (r_idx, r) in readings.iter().enumerate() {
        for d in &r.shigure_decls {
            if let ShigureDeclAst::Presentation(raw) = d {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                let checked = check_presentation(raw, r_idx, &r.name.name, checker, control)?;
                out.presentations.insert(checked.name.clone(), checked);
            }
        }
    }

    // Pass 3: comparisons, change_specs, eval_conditions
    for (r_idx, r) in readings.iter().enumerate() {
        for d in &r.shigure_decls {
            match d {
                ShigureDeclAst::Comparison(raw) => {
                    E::checkpoint(control, Checkpoint::LawSemantics)?;
                    let mut ctx = ShigureDeclCtx {
                        r_idx,
                        reading_name: &r.name.name,
                        checker,
                        index: &index,
                        decls: &out,
                        edges: &mut shigure_edges,
                        control,
                    };
                    let checked = check_comparison(raw, &mut ctx)?;
                    out.comparisons.insert(checked.name.clone(), checked);
                }
                ShigureDeclAst::ChangeSpec(raw) => {
                    E::checkpoint(control, Checkpoint::LawSemantics)?;
                    let mut ctx = ShigureDeclCtx {
                        r_idx,
                        reading_name: &r.name.name,
                        checker,
                        index: &index,
                        decls: &out,
                        edges: &mut shigure_edges,
                        control,
                    };
                    let checked = check_change_spec(raw, &mut ctx)?;
                    out.change_specs.insert(checked.name.clone(), checked);
                }
                ShigureDeclAst::EvalCondition(raw) => {
                    E::checkpoint(control, Checkpoint::LawSemantics)?;
                    let checked = check_eval_condition(raw, &r.name.name, control)?;
                    out.eval_conditions.insert(checked.name.clone(), checked);
                }
                ShigureDeclAst::Presentation(_)
                | ShigureDeclAst::Task(_)
                | ShigureDeclAst::Diagram(_)
                | ShigureDeclAst::Path(_)
                | ShigureDeclAst::Transfer(_)
                | ShigureDeclAst::Family(_)
                | ShigureDeclAst::Robustness(_)
                | ShigureDeclAst::Chevalley(_)
                | ShigureDeclAst::Observations(_)
                | ShigureDeclAst::Lift(_)
                | ShigureDeclAst::Artin(_)
                | ShigureDeclAst::Diagnostics(_)
                | ShigureDeclAst::Atlas(_)
                | ShigureDeclAst::Occurrence(_)
                | ShigureDeclAst::Partial(_)
                | ShigureDeclAst::Revision(_)
                | ShigureDeclAst::Multisource(_)
                | ShigureDeclAst::RepairObs(_)
                | ShigureDeclAst::MigrationPlan(_)
                | ShigureDeclAst::Visibility(_)
                | ShigureDeclAst::SafeScheme(_)
                | ShigureDeclAst::MultiLift(_)
                | ShigureDeclAst::OpenRepair(_)
                | ShigureDeclAst::HankelRealization(_)
                | ShigureDeclAst::IntegerObstruction(_) => {}
            }
        }
    }

    // Pass 3.5: Phase 3 families (depends on presentations, comparisons, change_specs)
    super::check_phase3_tasks::check_all_families(
        checker,
        &index,
        &mut out,
        &mut shigure_edges,
        control,
    )?;

    // Pass 4: tasks, diagrams, paths, transfers, and Phase 3 tasks
    for (r_idx, r) in readings.iter().enumerate() {
        for d in &r.shigure_decls {
            match d {
                ShigureDeclAst::Task(raw) => {
                    E::checkpoint(control, Checkpoint::LawSemantics)?;
                    let mut ctx = ShigureDeclCtx {
                        r_idx,
                        reading_name: &r.name.name,
                        checker,
                        index: &index,
                        decls: &out,
                        edges: &mut shigure_edges,
                        control,
                    };
                    let checked = check_task(raw, &mut ctx)?;
                    out.tasks.insert(checked.name.clone(), checked);
                }
                ShigureDeclAst::Diagram(raw) => {
                    E::checkpoint(control, Checkpoint::LawSemantics)?;
                    let mut ctx = ShigureDeclCtx {
                        r_idx,
                        reading_name: &r.name.name,
                        checker,
                        index: &index,
                        decls: &out,
                        edges: &mut shigure_edges,
                        control,
                    };
                    let checked = check_diagram(raw, &mut ctx)?;
                    out.diagrams.insert(checked.name.clone(), checked);
                }
                ShigureDeclAst::Path(raw) => {
                    E::checkpoint(control, Checkpoint::LawSemantics)?;
                    let mut ctx = ShigureDeclCtx {
                        r_idx,
                        reading_name: &r.name.name,
                        checker,
                        index: &index,
                        decls: &out,
                        edges: &mut shigure_edges,
                        control,
                    };
                    let checked = check_path(raw.as_ref(), &mut ctx)?;
                    out.paths.insert(checked.name.clone(), checked);
                }
                ShigureDeclAst::Transfer(raw) => {
                    E::checkpoint(control, Checkpoint::LawSemantics)?;
                    let mut ctx = ShigureDeclCtx {
                        r_idx,
                        reading_name: &r.name.name,
                        checker,
                        index: &index,
                        decls: &out,
                        edges: &mut shigure_edges,
                        control,
                    };
                    let checked = check_transfer(raw, &mut ctx)?;
                    out.transfers.insert(checked.name.clone(), checked);
                }
                ShigureDeclAst::Presentation(_)
                | ShigureDeclAst::Comparison(_)
                | ShigureDeclAst::ChangeSpec(_)
                | ShigureDeclAst::EvalCondition(_)
                | ShigureDeclAst::Family(_)
                | ShigureDeclAst::Robustness(_)
                | ShigureDeclAst::Chevalley(_)
                | ShigureDeclAst::Observations(_)
                | ShigureDeclAst::Lift(_)
                | ShigureDeclAst::Artin(_)
                | ShigureDeclAst::Diagnostics(_)
                | ShigureDeclAst::Atlas(_)
                | ShigureDeclAst::Occurrence(_)
                | ShigureDeclAst::Partial(_)
                | ShigureDeclAst::Revision(_)
                | ShigureDeclAst::Multisource(_)
                | ShigureDeclAst::RepairObs(_)
                | ShigureDeclAst::MigrationPlan(_)
                | ShigureDeclAst::Visibility(_)
                | ShigureDeclAst::SafeScheme(_)
                | ShigureDeclAst::MultiLift(_)
                | ShigureDeclAst::OpenRepair(_)
                | ShigureDeclAst::HankelRealization(_)
                | ShigureDeclAst::IntegerObstruction(_) => {}
            }
        }
    }
    super::check_phase3_tasks::check_all_phase3_tasks(
        checker,
        &index,
        &mut out,
        &mut shigure_edges,
        control,
    )?;
    super::check_phase4_lift_artin::check_all_phase4_tasks(checker, &mut out, control)?;
    super::check_phase5_rev::check_all_phase5_tasks(checker, &mut out, control)?;
    super::check_ch21::check_all_ch21_tasks(
        checker,
        &index,
        &mut out,
        &mut shigure_edges,
        control,
    )?;
    super::check_app_e::check_all_app_e_tasks(checker, &mut out, control)?;
    super::check_ch20::check_all_ch20_tasks(checker, &mut out, control)?;
    super::check_ch24::check_all_ch24_tasks(checker, &mut out, control)?;
    super::check_ch12::check_all_ch12_tasks(checker, &mut out, control)?;
    super::check_ch11::check_all_ch11_tasks(checker, &mut out, control)?;
    super::check_ch23::check_all_ch23_tasks(checker, &mut out, control)?;
    super::check_ch16::check_all_ch16_tasks(checker, &mut out, control)?;

    // reading 間の依存グラフ非循環性（通常宣言と SHIGURE 宣言の混合循環も含む）を検査する。
    if !shigure_edges.is_empty() {
        checker.reading_edges.extend(shigure_edges);
        checker.check_reading_cycles()?;
    }

    Ok(out)
}

pub(super) fn check_coeff_domain<E: InputError>(
    raw: &RawCoeffDomain,
    control: &Control,
) -> CResult<ShigureCoeffDomain, E> {
    match raw {
        RawCoeffDomain::Z(_) => Ok(ShigureCoeffDomain::Z),
        RawCoeffDomain::Q(_) => Ok(ShigureCoeffDomain::Q),
        RawCoeffDomain::Fp { modulus, span } => {
            let p = parse_prime(modulus, *span, control)?;
            Ok(ShigureCoeffDomain::Fp(p))
        }
    }
}

pub(super) fn check_point_domain<E: InputError>(
    raw: &RawPointDomain,
    control: &Control,
) -> CResult<ShigurePointDomain, E> {
    match raw {
        RawPointDomain::AlgebraicClosure(_) => Ok(ShigurePointDomain::AlgebraicClosure),
        RawPointDomain::RationalPoints(_) => Ok(ShigurePointDomain::RationalPoints),
        RawPointDomain::IntegerPoints(_) => Ok(ShigurePointDomain::IntegerPoints),
        RawPointDomain::UniversalRing(_) => Ok(ShigurePointDomain::UniversalRing),
        RawPointDomain::FiniteFieldPoints { modulus, span } => {
            let p = parse_prime(modulus, *span, control)?;
            Ok(ShigurePointDomain::FiniteFieldPoints(p))
        }
    }
}

fn parse_prime<E: InputError>(modulus: &str, span: Span, control: &Control) -> CResult<BigUint, E> {
    let p = modulus
        .parse::<BigUint>()
        .map_err(|_| Box::new(Issue::law(Code::Syntax, span, "invalid prime modulus")))?;
    let prime = is_prime_controlled::<E>(&p, control, Checkpoint::LawSemantics)?;
    if !prime {
        return Err(Box::new(Issue::law(
            Code::Type,
            span,
            format!("Fp modulus `{modulus}` must be prime"),
        ))
        .into());
    }
    Ok(p)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum LiteralDomainRule<'a> {
    Exact(&'a ShigureCoeffDomain),
    /// `algebraic_closure` / `rational_points`: `Z`/`Q` のみ許可、`fp(...)` は拒否。
    NonFp,
    /// `universal_ring` 単独（`task` 側で `spec.coeff_domain` に照合する）。
    Any,
}

pub(super) fn check_poly_literals<E: InputError>(
    expr: &ShigurePolyExpr,
    rule: LiteralDomainRule<'_>,
    span: Span,
    control: &Control,
) -> CResult<(), E> {
    stacker::maybe_grow(RED_ZONE, STACK_STEP, || {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        match expr {
            ShigurePolyExpr::Var(_) => Ok(()),
            ShigurePolyExpr::Int(n) => {
                if let LiteralDomainRule::Exact(ShigureCoeffDomain::Fp(p)) = rule {
                    let valid = n.to_biguint().is_some_and(|u| &u < p);
                    if !valid {
                        return Err(Box::new(Issue::law(
                            Code::Type,
                            span,
                            format!(
                                "integer literal `{n}` in Fp({p}) must satisfy 0 <= value < {p}"
                            ),
                        ))
                        .into());
                    }
                }
                Ok(())
            }
            ShigurePolyExpr::Rat { .. } => {
                if let LiteralDomainRule::Exact(d) = rule
                    && !matches!(d, ShigureCoeffDomain::Q)
                {
                    return Err(Box::new(Issue::law(
                        Code::Type,
                        span,
                        "rational literal `rat(n,d)` is only valid in coefficient domain Q",
                    ))
                    .into());
                }
                Ok(())
            }
            ShigurePolyExpr::Fp { value, modulus } => {
                let prime = is_prime_controlled::<E>(modulus, control, Checkpoint::LawSemantics)?;
                if !prime {
                    return Err(Box::new(Issue::law(
                        Code::Type,
                        span,
                        format!("Fp literal modulus `{modulus}` must be prime"),
                    ))
                    .into());
                }
                if value >= modulus {
                    return Err(Box::new(Issue::law(
                        Code::Type,
                        span,
                        format!("Fp literal `{value}` must satisfy 0 <= value < {modulus}"),
                    ))
                    .into());
                }
                match rule {
                    LiteralDomainRule::NonFp => {
                        return Err(Box::new(Issue::law(
                            Code::Type,
                            span,
                            "Fp literal is incompatible with characteristic-0 point domain",
                        ))
                        .into());
                    }
                    LiteralDomainRule::Exact(ShigureCoeffDomain::Fp(expected))
                        if expected == modulus => {}
                    LiteralDomainRule::Exact(_) => {
                        return Err(Box::new(Issue::law(
                            Code::Type,
                            span,
                            "Fp literal modulus does not match declaration coefficient domain",
                        ))
                        .into());
                    }
                    LiteralDomainRule::Any => {}
                }
                Ok(())
            }
            ShigurePolyExpr::Neg(a) | ShigurePolyExpr::Pow(a, _) => {
                check_poly_literals(a, rule, span, control)
            }
            ShigurePolyExpr::Add(a, b)
            | ShigurePolyExpr::Sub(a, b)
            | ShigurePolyExpr::Mul(a, b) => {
                check_poly_literals(a, rule.clone(), span, control)?;
                check_poly_literals(b, rule, span, control)
            }
        }
    })
}

pub(super) fn resolve_shigure_ref<E: InputError>(
    qname: &QName,
    expected: DeclCategory,
    r_idx: usize,
    reading_name: &str,
    checker: &Checker<'_, E>,
    index: &HashMap<String, (DeclCategory, Span, usize)>,
    edges: &mut Vec<(usize, usize, Span)>,
) -> CResult<String, E> {
    let parts: Vec<&str> = qname.parts.iter().map(|p| p.name.as_str()).collect();
    let resolved = match parts.as_slice() {
        [short] => full(reading_name, &[short]),
        [prefix, short] => {
            if let Some(target_reading) = checker.aliases[r_idx].get(*prefix) {
                full(target_reading, &[short])
            } else {
                full(prefix, &[short])
            }
        }
        _ => {
            return reference(
                qname.span(),
                format!("invalid SHIGURE declaration reference `{}`", qname.text()),
            );
        }
    };
    let Some((cat, _, target_r_idx)) = index.get(&resolved) else {
        return reference(
            qname.span(),
            format!("unknown SHIGURE declaration `{}`", qname.text()),
        );
    };
    if *cat != expected {
        return Err(Box::new(Issue::law(
            Code::Type,
            qname.span(),
            format!("SHIGURE declaration `{resolved}` has unexpected kind"),
        ))
        .into());
    }
    if *target_r_idx != r_idx {
        edges.push((r_idx, *target_r_idx, qname.span()));
    }
    Ok(resolved)
}

/// 反復走査で `ShigurePolyExpr::Var` がすべて許可変数集合に含まれることを検査する。
pub(super) fn check_poly_vars<E: InputError>(
    expr: &ShigurePolyExpr,
    allowed: &HashSet<&str>,
    span: Span,
    context: &str,
    control: &Control,
) -> CResult<(), E> {
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        match node {
            ShigurePolyExpr::Var(v) => {
                if !allowed.contains(v.as_str()) {
                    return reference(span, format!("unknown variable `{v}` in {context}"));
                }
            }
            ShigurePolyExpr::Int(_) | ShigurePolyExpr::Rat { .. } | ShigurePolyExpr::Fp { .. } => {}
            ShigurePolyExpr::Neg(a) | ShigurePolyExpr::Pow(a, _) => stack.push(a),
            ShigurePolyExpr::Add(a, b)
            | ShigurePolyExpr::Sub(a, b)
            | ShigurePolyExpr::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
        }
    }
    Ok(())
}

/// 表示内の全式（`state_laws`・`operations`・`observations`）に対し、
/// 変数参照と名前空間衝突（座標・引数・パラメータ）を検査する。
/// `params == None` のとき `before` 表示としてパラメータを一切許可しない。
pub(super) fn check_presentation_vars<E: InputError>(
    pres: &ShigurePresentation,
    params: Option<&HashSet<&str>>,
    control: &Control,
) -> CResult<(), E> {
    let mut phase_coords: HashMap<&str, HashSet<&str>> = HashMap::new();
    for ph in &pres.phases {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        let mut coords: HashSet<&str> = HashSet::new();
        for c in &ph.coords {
            E::checkpoint(control, Checkpoint::LawSemantics)?;
            if let Some(ps) = params
                && ps.contains(c.name.as_str())
            {
                return duplicate(
                    c.span,
                    format!(
                        "coordinate `{}` in `{}.{}` collides with change_spec parameter",
                        c.name, pres.name, ph.name
                    ),
                );
            }
            coords.insert(c.name.as_str());
        }
        let mut allowed = coords.clone();
        if let Some(ps) = params {
            allowed.extend(ps.iter().copied());
        }
        for l in &ph.state_laws {
            let ctx = format!("{}.{}.{}", pres.name, ph.name, l.name);
            check_poly_vars(&l.expr, &allowed, l.span, &ctx, control)?;
        }
        phase_coords.insert(ph.name.as_str(), coords);
    }

    for op in &pres.operations {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        let mut allowed = phase_coords[op.source_phase.as_str()].clone();
        for (a_name, _) in &op.args {
            E::checkpoint(control, Checkpoint::LawSemantics)?;
            if let Some(ps) = params
                && ps.contains(a_name.as_str())
            {
                return duplicate(
                    op.span,
                    format!(
                        "argument `{a_name}` in `{}.{}` collides with change_spec parameter",
                        pres.name, op.name
                    ),
                );
            }
            allowed.insert(a_name.as_str());
        }
        if let Some(ps) = params {
            allowed.extend(ps.iter().copied());
        }
        for l in &op.domain_laws {
            let ctx = format!("{}.{}.domain_law.{}", pres.name, op.name, l.name);
            check_poly_vars(&l.expr, &allowed, l.span, &ctx, control)?;
        }
        for (u_name, u_expr) in &op.updates {
            let ctx = format!("{}.{}.{u_name}", pres.name, op.name);
            check_poly_vars(u_expr, &allowed, op.span, &ctx, control)?;
        }
    }

    for obs in &pres.observations {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        let mut allowed = phase_coords[obs.phase.as_str()].clone();
        if let Some(ps) = params {
            allowed.extend(ps.iter().copied());
        }
        let ctx = format!("{}.{}.{}", pres.name, obs.phase, obs.name);
        for comp in &obs.components {
            check_poly_vars(comp, &allowed, obs.span, &ctx, control)?;
        }
    }
    Ok(())
}
