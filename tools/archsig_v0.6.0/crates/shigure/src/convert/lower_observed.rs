//! ArchMap の `@snapshot/subject`・複数 subject 解決・依存スカラー/Architecture 上書き注入。

use super::lower_expr::{conv_err, origin_to_source_refs};
use super::{OverrideValue, ShigureBindings};
use crate::ir::change::{ChangeSpec, EvalCondition};
use crate::ir::presentation::{ComparisonPair, CoordValue};
use crate::ir::provenance::{OriginKind, SourceRef};
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::ir::validate::ValidationError;
use archsig_input::archmap::{CheckedArchMap, Field, Slot, Snapshot, Subject, Value};
use archsig_input::law::shigure::ObservedSubjectRef;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::collections::BTreeSet;

/// `observed` 参照の正規化済み識別形式。
#[derive(Clone, Copy)]
pub(crate) enum ObservedLookup<'a> {
    Entity { entity: &'a str, field: &'a str },
    Subject(&'a ObservedSubjectRef),
}

impl<'a> ObservedLookup<'a> {
    pub(crate) fn missing_label(self) -> String {
        match self {
            ObservedLookup::Entity { entity, field } => {
                if field.starts_with(&format!("{entity}.")) {
                    field.to_owned()
                } else {
                    format!("{entity}.{field}")
                }
            }
            ObservedLookup::Subject(obs) => {
                format!("@{}/{}.{}", obs.snapshot, obs.subject, obs.field)
            }
        }
    }
}

/// `ScalarLit` を指定係数域 `domain` へ整合検証・正規化する（暗黙近似は行わない）。
pub(crate) fn normalize_scalar_lit(
    lit: &ScalarLit,
    domain: &CoeffDomain,
    context: &str,
) -> Result<ScalarLit, ValidationError> {
    match (lit, domain) {
        (ScalarLit::Z(n), CoeffDomain::Z) => Ok(ScalarLit::Z(n.clone())),
        (ScalarLit::Z(n), CoeffDomain::Q) => Ok(ScalarLit::Q {
            num: n.clone(),
            den: BigInt::one(),
        }),
        (ScalarLit::Z(n), CoeffDomain::Fp(p)) => {
            let Some(u) = n.to_biguint() else {
                return Err(ValidationError::InvalidFpLiteral {
                    context: context.to_owned(),
                });
            };
            if &u >= p {
                return Err(ValidationError::InvalidFpLiteral {
                    context: context.to_owned(),
                });
            }
            Ok(ScalarLit::Fp {
                value: u,
                modulus: p.clone(),
            })
        }
        (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
            if *den <= BigInt::zero() {
                return Err(ValidationError::InvalidRational {
                    context: context.to_owned(),
                });
            }
            let g = num.gcd(den);
            Ok(ScalarLit::Q {
                num: num / &g,
                den: den / g,
            })
        }
        (ScalarLit::Q { .. }, _) => Err(ValidationError::DomainMismatch {
            expected: domain.clone(),
            actual: CoeffDomain::Q,
            context: context.to_owned(),
        }),
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(expected)) if expected == modulus => {
            if value >= modulus {
                return Err(ValidationError::InvalidFpLiteral {
                    context: context.to_owned(),
                });
            }
            Ok(ScalarLit::Fp {
                value: value.clone(),
                modulus: modulus.clone(),
            })
        }
        (ScalarLit::Fp { modulus, .. }, _) => Err(ValidationError::DomainMismatch {
            expected: domain.clone(),
            actual: CoeffDomain::Fp(modulus.clone()),
            context: context.to_owned(),
        }),
    }
}

pub(crate) fn archmap_value_to_scalar(
    value: &Value,
    domain: &CoeffDomain,
    context: &str,
) -> Result<ScalarLit, ValidationError> {
    match (value, domain) {
        (Value::Z(n), CoeffDomain::Z) => Ok(ScalarLit::Z(n.clone())),
        (Value::Q(num, den), CoeffDomain::Q) => {
            if *den <= BigInt::zero() {
                return Err(ValidationError::InvalidRational {
                    context: context.to_owned(),
                });
            }
            let g = num.gcd(den);
            Ok(ScalarLit::Q {
                num: num / &g,
                den: den / g,
            })
        }
        (Value::Fp(val), CoeffDomain::Fp(modulus)) => {
            if val >= modulus {
                return Err(ValidationError::InvalidFpLiteral {
                    context: context.to_owned(),
                });
            }
            Ok(ScalarLit::Fp {
                value: val.clone(),
                modulus: modulus.clone(),
            })
        }
        _ => Err(conv_err(format!(
            "observed field `{context}` value does not match presentation coefficient domain `{domain}`"
        ))),
    }
}

fn find_explicit_subject<'a>(
    archmap: &'a CheckedArchMap,
    snapshot_id: &str,
    subject_id: &str,
    context: &str,
) -> Result<(&'a Snapshot, &'a Subject), ValidationError> {
    let snap = archmap
        .snapshots()
        .iter()
        .find(|s| s.id == snapshot_id)
        .ok_or_else(|| ValidationError::UnknownRef {
            kind: "snapshot",
            name: snapshot_id.to_owned(),
            context: context.to_owned(),
        })?;
    let subj = snap
        .subjects
        .iter()
        .find(|subj| subj.id == subject_id)
        .ok_or_else(|| ValidationError::UnknownRef {
            kind: "subject",
            name: format!("@{snapshot_id}/{subject_id}"),
            context: context.to_owned(),
        })?;
    Ok((snap, subj))
}

/// Entity 型および明示 binding・snapshot フィルタから ArchMap 上の一意 `(Snapshot, Subject)` を解決する。
pub(crate) fn resolve_entity_subject<'a>(
    archmap: &'a CheckedArchMap,
    snapshot_id: Option<&str>,
    bindings: &ShigureBindings,
    coord_name: Option<&str>,
    entity: &str,
) -> Result<Option<(&'a Snapshot, &'a Subject)>, ValidationError> {
    let explicit_target = coord_name
        .and_then(|c| bindings.subject_bindings.get(c))
        .or_else(|| bindings.subject_bindings.get(entity))
        .or_else(|| {
            entity
                .rsplit_once('.')
                .and_then(|(_, short)| bindings.subject_bindings.get(short))
        });

    if let Some(target) = explicit_target {
        if let Some(sid) = snapshot_id
            && target.snapshot != sid
        {
            return Err(conv_err(format!(
                "bound subject `@{}/{}` is outside snapshot `{sid}`",
                target.snapshot, target.subject
            )));
        }
        let (snap, subj) = find_explicit_subject(
            archmap,
            &target.snapshot,
            &target.subject,
            "ShigureBindings::subject_bindings",
        )?;
        if subj.ty.as_str() != entity {
            return Err(conv_err(format!(
                "bound subject `@{}/{}` has entity type `{}`, expected `{entity}`",
                target.snapshot, target.subject, subj.ty
            )));
        }
        return Ok(Some((snap, subj)));
    }

    if !bindings.subject_bindings.is_empty() {
        let mut bound_matches: Vec<(&Snapshot, &Subject)> = Vec::new();
        let mut seen = BTreeSet::new();
        for target in bindings.subject_bindings.values() {
            if let Some(sid) = snapshot_id
                && target.snapshot != sid
            {
                continue;
            }
            if !seen.insert((target.snapshot.as_str(), target.subject.as_str())) {
                continue;
            }
            let (snap, subj) = find_explicit_subject(
                archmap,
                &target.snapshot,
                &target.subject,
                "ShigureBindings::subject_bindings",
            )?;
            if subj.ty.as_str() == entity {
                bound_matches.push((snap, subj));
            }
        }
        if bound_matches.len() == 1 {
            return Ok(Some(bound_matches[0]));
        }
        if bound_matches.len() > 1 {
            let candidates: Vec<String> = bound_matches
                .iter()
                .map(|(s, subj)| format!("@{}/{}", s.id, subj.id))
                .collect();
            return Err(conv_err(format!(
                "ambiguous observed subjects for entity `{entity}` among bound targets ({}: [{}]); specify `observed @snapshot/subject.field` or `bind.<name>=@snapshot/subject`",
                bound_matches.len(),
                candidates.join(", ")
            )));
        }
    }

    let mut matches: Vec<(&Snapshot, &Subject)> = Vec::new();
    for snap in archmap.snapshots() {
        if let Some(sid) = snapshot_id
            && snap.id != sid
        {
            continue;
        }
        for subj in &snap.subjects {
            if subj.ty.as_str() == entity {
                matches.push((snap, subj));
            }
        }
    }
    if matches.len() > 1 {
        let candidates: Vec<String> = matches
            .iter()
            .map(|(s, subj)| format!("@{}/{}", s.id, subj.id))
            .collect();
        return Err(conv_err(format!(
            "ambiguous observed subjects for entity `{entity}` (found {}: [{}]); specify `observed @snapshot/subject.field` or `bind.<name>=@snapshot/subject`",
            matches.len(),
            candidates.join(", ")
        )));
    }
    Ok(matches.first().copied())
}

fn find_field_on_subject<'a>(
    snap: &Snapshot,
    subj: &'a Subject,
    field: &str,
    entity_checked: bool,
) -> Result<&'a Field, ValidationError> {
    if entity_checked {
        subj.fields.iter().find(|f| f.name.as_str() == field)
    } else {
        let qualified = format!("{}.{field}", subj.ty);
        subj.fields
            .iter()
            .find(|f| f.name.as_str() == qualified || f.name.as_str() == field)
    }
    .ok_or_else(|| ValidationError::UnknownRef {
        kind: "archmap field",
        name: field.to_owned(),
        context: format!("{}:{}", snap.id, subj.id),
    })
}

fn resolve_target_and_field<'a>(
    archmap: &'a CheckedArchMap,
    snapshot_id: Option<&str>,
    bindings: &ShigureBindings,
    coord_name: Option<&str>,
    lookup: ObservedLookup<'_>,
) -> Result<Option<(&'a Snapshot, &'a Subject, &'a Field)>, ValidationError> {
    match lookup {
        ObservedLookup::Subject(obs) => {
            let (snap, subj) = find_explicit_subject(
                archmap,
                &obs.snapshot,
                &obs.subject,
                &format!("observed @{}/{}", obs.snapshot, obs.subject),
            )?;
            if let Some(expected_ent) = &obs.entity
                && subj.ty.as_str() != expected_ent.as_str()
            {
                return Err(conv_err(format!(
                    "subject `@{}/{}` has entity type `{}`, expected `{expected_ent}`",
                    obs.snapshot, obs.subject, subj.ty
                )));
            }
            let field = find_field_on_subject(snap, subj, &obs.field, obs.entity.is_some())?;
            Ok(Some((snap, subj, field)))
        }
        ObservedLookup::Entity { entity, field } => {
            let Some((snap, subj)) =
                resolve_entity_subject(archmap, snapshot_id, bindings, coord_name, entity)?
            else {
                return Ok(None);
            };
            let field_obj = find_field_on_subject(snap, subj, field, true)?;
            Ok(Some((snap, subj, field_obj)))
        }
    }
}

fn lookup_scalar_binding<'a>(
    bindings: &'a ShigureBindings,
    coord_name: Option<&str>,
    lookup: ObservedLookup<'_>,
) -> Option<(&'a str, &'a ScalarLit)> {
    if bindings.scalar_bindings.is_empty() {
        return None;
    }
    if let Some(cname) = coord_name
        && let Some((k, v)) = bindings.scalar_bindings.get_key_value(cname)
    {
        return Some((k.as_str(), v));
    }
    match lookup {
        ObservedLookup::Entity { field, .. } => bindings
            .scalar_bindings
            .get_key_value(field)
            .or_else(|| {
                field
                    .rsplit_once('.')
                    .and_then(|(_, short)| bindings.scalar_bindings.get_key_value(short))
            })
            .map(|(k, v)| (k.as_str(), v)),
        ObservedLookup::Subject(obs) => {
            let full_at = format!("@{}/{}.{}", obs.snapshot, obs.subject, obs.field);
            bindings
                .scalar_bindings
                .get_key_value(&full_at)
                .or_else(|| bindings.scalar_bindings.get_key_value(&obs.field))
                .or_else(|| {
                    obs.field
                        .rsplit_once('.')
                        .and_then(|(_, short)| bindings.scalar_bindings.get_key_value(short))
                })
                .map(|(k, v)| (k.as_str(), v))
        }
    }
}

pub(crate) fn resolve_observed_coord_bound(
    archmap: &CheckedArchMap,
    snapshot_id: Option<&str>,
    bindings: &ShigureBindings,
    coord_name: Option<&str>,
    lookup: ObservedLookup<'_>,
    domain: &CoeffDomain,
    fallback_law_ref: &SourceRef,
) -> Result<(CoordValue, Vec<SourceRef>), ValidationError> {
    if let Some((bind_key, lit)) = lookup_scalar_binding(bindings, coord_name, lookup) {
        let norm = normalize_scalar_lit(lit, domain, bind_key)?;
        let dep_src = bindings
            .dep_origins
            .get(bind_key)
            .map_or("cli_binding", String::as_str);
        let src_ref = SourceRef::new(dep_src, OriginKind::HumanAdopted)
            .with_atom_ref(format!("dep:{dep_src}:{bind_key}"));
        return Ok((CoordValue::Observed(norm), vec![src_ref]));
    }

    let Some((snap, subj, field_obj)) =
        resolve_target_and_field(archmap, snapshot_id, bindings, coord_name, lookup)?
    else {
        let label = lookup.missing_label();
        let missing_ref = fallback_law_ref
            .clone()
            .with_atom_ref(format!("missing_subject:{label}"));
        return Ok((CoordValue::Missing, vec![missing_ref]));
    };

    let field_full = field_obj.name.as_str();
    let override_key = (snap.id.clone(), subj.id.clone(), field_full.to_owned());
    if let Some(override_val) = bindings.archmap_overrides.get(&override_key) {
        let OverrideValue::Scalar(lit_raw) = override_val else {
            return Err(conv_err(format!(
                "override for `{field_full}` must have scalar value compatible with `{domain}`"
            )));
        };
        let lit = normalize_scalar_lit(lit_raw, domain, field_full)?;
        let dep_src = bindings
            .dep_origins
            .get(&format!("arch:{}:{}:{}", snap.id, subj.id, field_full))
            .or_else(|| bindings.dep_origins.get("architecture"))
            .map_or("architecture_override", String::as_str);
        let src = SourceRef::new(dep_src, OriginKind::HumanAdopted)
            .with_atom_ref(format!("{}:{}:{}:override", snap.id, subj.id, field_full));
        return Ok((CoordValue::Observed(lit), vec![src]));
    }

    match &field_obj.slot {
        Slot::Missing => {
            let origin = archmap
                .origins()
                .iter()
                .find(|o| o.id == subj.origin)
                .ok_or_else(|| ValidationError::UnknownRef {
                    kind: "origin",
                    name: subj.origin.clone(),
                    context: format!("{}:{}", snap.id, subj.id),
                })?;
            let atom_slot = format!("{}:{}:{}", snap.id, subj.id, field_full);
            let refs = origin_to_source_refs(origin, Some(atom_slot))?;
            Ok((CoordValue::Missing, refs))
        }
        Slot::Known {
            atom,
            origin: origin_id,
            value,
            ..
        } => {
            let origin = archmap
                .origins()
                .iter()
                .find(|o| o.id == *origin_id)
                .ok_or_else(|| ValidationError::UnknownRef {
                    kind: "origin",
                    name: origin_id.clone(),
                    context: format!("{}:{}:{atom}", snap.id, subj.id),
                })?;
            let atom_ref = format!("{}:{}:{}:{atom}", snap.id, subj.id, field_full);
            let refs = origin_to_source_refs(origin, Some(atom_ref))?;
            let lit = archmap_value_to_scalar(value, domain, field_full)?;
            Ok((CoordValue::Observed(lit), refs))
        }
    }
}

pub(crate) fn resolve_observed_symbolic_bound(
    archmap: &CheckedArchMap,
    snapshot_id: Option<&str>,
    bindings: &ShigureBindings,
    coord_name: Option<&str>,
    lookup: ObservedLookup<'_>,
    fallback_law_ref: &SourceRef,
) -> Result<(Option<String>, Vec<SourceRef>), ValidationError> {
    let Some((snap, subj, field_obj)) =
        resolve_target_and_field(archmap, snapshot_id, bindings, coord_name, lookup)?
    else {
        let label = lookup.missing_label();
        let missing_ref = fallback_law_ref
            .clone()
            .with_atom_ref(format!("missing_subject:{label}"));
        return Ok((None, vec![missing_ref]));
    };

    let field_full = field_obj.name.as_str();
    if let Some(ov) =
        bindings
            .archmap_overrides
            .get(&(snap.id.clone(), subj.id.clone(), field_full.to_owned()))
    {
        let text = match ov {
            OverrideValue::Text(s) => s.clone(),
            OverrideValue::Bool(b) => b.to_string(),
            OverrideValue::Scalar(lit) => format_scalar_lit(lit, field_full)?,
        };
        let dep_src = bindings
            .dep_origins
            .get(&format!("arch:{}:{}:{}", snap.id, subj.id, field_full))
            .or_else(|| bindings.dep_origins.get("architecture"))
            .map_or("architecture_override", String::as_str);
        let src = SourceRef::new(dep_src, OriginKind::HumanAdopted)
            .with_atom_ref(format!("{}:{}:{}:override", snap.id, subj.id, field_full));
        return Ok((Some(text), vec![src]));
    }

    match &field_obj.slot {
        Slot::Missing => {
            let origin = archmap
                .origins()
                .iter()
                .find(|o| o.id == subj.origin)
                .ok_or_else(|| ValidationError::UnknownRef {
                    kind: "origin",
                    name: subj.origin.clone(),
                    context: format!("{}:{}", snap.id, subj.id),
                })?;
            let atom_slot = format!("{}:{}:{}", snap.id, subj.id, field_full);
            let refs = origin_to_source_refs(origin, Some(atom_slot))?;
            Ok((None, refs))
        }
        Slot::Known {
            atom,
            origin: origin_id,
            value,
            ..
        } => {
            let origin = archmap
                .origins()
                .iter()
                .find(|o| o.id == *origin_id)
                .ok_or_else(|| ValidationError::UnknownRef {
                    kind: "origin",
                    name: origin_id.clone(),
                    context: format!("{}:{}:{atom}", snap.id, subj.id),
                })?;
            let atom_ref = format!("{}:{}:{}:{atom}", snap.id, subj.id, field_full);
            let refs = origin_to_source_refs(origin, Some(atom_ref))?;
            format_symbolic_archmap_value(value, field_full).map(|s| (Some(s), refs))
        }
    }
}

fn format_scalar_lit(lit: &ScalarLit, field_full: &str) -> Result<String, ValidationError> {
    match lit {
        ScalarLit::Z(n) => Ok(n.to_string()),
        ScalarLit::Fp { value, .. } => Ok(value.to_string()),
        ScalarLit::Q { num, den } => {
            if *den <= BigInt::zero() {
                return Err(ValidationError::InvalidRational {
                    context: field_full.to_owned(),
                });
            }
            let g = num.gcd(den);
            let nn = num / &g;
            let dd = den / g;
            if dd == BigInt::one() {
                Ok(nn.to_string())
            } else {
                Ok(format!("{nn}/{dd}"))
            }
        }
    }
}

fn format_symbolic_archmap_value(
    value: &Value,
    field_full: &str,
) -> Result<String, ValidationError> {
    match value {
        Value::Text(s) => Ok(s.clone()),
        Value::Bool(b) => Ok(b.to_string()),
        Value::Z(n) => Ok(n.to_string()),
        Value::Fp(n) => Ok(n.to_string()),
        Value::Q(num, den) => {
            if *den <= BigInt::zero() {
                return Err(ValidationError::InvalidRational {
                    context: field_full.to_owned(),
                });
            }
            let g = num.gcd(den);
            let nn = num / &g;
            let dd = den / g;
            if dd == BigInt::one() {
                Ok(nn.to_string())
            } else {
                Ok(format!("{nn}/{dd}"))
            }
        }
        _ => Err(conv_err(format!(
            "observed symbolic field `{field_full}` must have Z, Q, Fp, Text, or Bool value"
        ))),
    }
}

/// `ShigureMemberCoordValue` の全変種（`ObservedField` / `ObservedSubjectField` 含む）を解決する。
#[allow(clippy::too_many_arguments)]
pub(crate) fn resolve_member_coord_val(
    val: &archsig_input::law::shigure::ShigureMemberCoordValue,
    archmap: &CheckedArchMap,
    snapshot_id: Option<&str>,
    bindings: &ShigureBindings,
    coord_name: Option<&str>,
    coeff_domain: &CoeffDomain,
    fallback_ref: &SourceRef,
    context: &str,
    origins: &mut BTreeSet<SourceRef>,
) -> Result<(CoordValue, String), ValidationError> {
    use archsig_input::law::shigure::ShigureMemberCoordValue as M;
    match val {
        M::Literal(lit) => Ok((
            CoordValue::Observed(super::lower_expr::lower_scalar_lit(
                lit,
                coeff_domain,
                context,
            )?),
            context.to_owned(),
        )),
        M::ObservedField { entity, field, .. } => {
            let lookup = ObservedLookup::Entity { entity, field };
            let (cv, refs) = resolve_observed_coord_bound(
                archmap,
                snapshot_id,
                bindings,
                coord_name,
                lookup,
                coeff_domain,
                fallback_ref,
            )?;
            for r in refs {
                origins.insert(r);
            }
            Ok((cv, lookup.missing_label()))
        }
        M::ObservedSubjectField(obs) => {
            let lookup = ObservedLookup::Subject(obs);
            let (cv, refs) = resolve_observed_coord_bound(
                archmap,
                snapshot_id,
                bindings,
                coord_name,
                lookup,
                coeff_domain,
                fallback_ref,
            )?;
            for r in refs {
                origins.insert(r);
            }
            Ok((cv, lookup.missing_label()))
        }
        M::Missing => Ok((CoordValue::Missing, context.to_owned())),
    }
}

fn substitute_poly_scalars(
    expr: &PolyExpr,
    subs: &std::collections::BTreeMap<String, ScalarLit>,
) -> PolyExpr {
    match expr {
        PolyExpr::ParamVar(name) => match subs.get(name) {
            Some(lit) => PolyExpr::Const(lit.clone()),
            None => expr.clone(),
        },
        PolyExpr::Const(_)
        | PolyExpr::StateVar(_)
        | PolyExpr::ArgVar(_)
        | PolyExpr::Unobserved { .. } => expr.clone(),
        PolyExpr::Neg(a) => PolyExpr::Neg(Box::new(substitute_poly_scalars(a, subs))),
        PolyExpr::Add(a, b) => PolyExpr::Add(
            Box::new(substitute_poly_scalars(a, subs)),
            Box::new(substitute_poly_scalars(b, subs)),
        ),
        PolyExpr::Sub(a, b) => PolyExpr::Sub(
            Box::new(substitute_poly_scalars(a, subs)),
            Box::new(substitute_poly_scalars(b, subs)),
        ),
        PolyExpr::Mul(a, b) => PolyExpr::Mul(
            Box::new(substitute_poly_scalars(a, subs)),
            Box::new(substitute_poly_scalars(b, subs)),
        ),
        PolyExpr::Pow(a, e) => PolyExpr::Pow(Box::new(substitute_poly_scalars(a, subs)), *e),
    }
}

/// `bindings.scalar_bindings` に含まれる change/search パラメータを定数束縛し、
/// 多項式中の `ParamVar` を置換して `parameters` から取り除く。
pub(crate) fn bind_task_scalar_params(
    pair: &mut ComparisonPair,
    change_spec: &mut ChangeSpec,
    eval_condition: &mut Option<EvalCondition>,
    bindings: &ShigureBindings,
) -> Result<(), ValidationError> {
    if bindings.scalar_bindings.is_empty() || change_spec.parameters.is_empty() {
        return Ok(());
    }
    let mut subs = std::collections::BTreeMap::new();
    let mut remaining = Vec::with_capacity(change_spec.parameters.len());
    for param in &change_spec.parameters {
        if let Some(raw) = bindings.scalar_bindings.get(&param.name) {
            let norm = normalize_scalar_lit(raw, &param.coeff_domain, &param.name)?;
            subs.insert(param.name.clone(), norm);
            let src_name = bindings
                .dep_origins
                .get(&param.name)
                .map_or("cli_binding", String::as_str);
            let sref = SourceRef::new(src_name, OriginKind::HumanAdopted)
                .with_atom_ref(format!("param:{src_name}:{}", param.name));
            if !pair.after.provenance.origins.contains(&sref) {
                pair.after.provenance.origins.push(sref);
            }
        } else {
            remaining.push(param.clone());
        }
    }
    if subs.is_empty() {
        return Ok(());
    }
    change_spec.parameters = remaining;
    for phase in &mut pair.after.phases {
        for law in &mut phase.state_laws {
            law.polynomial = substitute_poly_scalars(&law.polynomial, &subs);
        }
    }
    for op in &mut pair.after.operations {
        for rhs in op.updates.values_mut() {
            *rhs = substitute_poly_scalars(rhs, &subs);
        }
    }
    for obs in &mut pair.after.observations {
        for comp in &mut obs.components {
            *comp = substitute_poly_scalars(comp, &subs);
        }
    }
    for cmp in &mut pair.state_comparisons {
        for rhs in cmp.map.values_mut() {
            *rhs = substitute_poly_scalars(rhs, &subs);
        }
    }
    if let Some(ec) = eval_condition {
        for item in ec
            .evaluations
            .iter_mut()
            .chain(ec.equations.iter_mut())
            .chain(ec.invertibles.iter_mut())
        {
            item.expr = substitute_poly_scalars(&item.expr, &subs);
        }
    }
    Ok(())
}
