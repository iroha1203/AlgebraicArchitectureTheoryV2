//! 型厳格な値表現（`EvalVal`）・トレース・環演算・比較・パターン照合。

use crate::error::{EvalError, EvalResult};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{
    BinaryOp, IrRat, IrValue, ProvenanceRef, ResourceLimitInfo, SourceLocation, TypedPattern,
    TypedPatternKind, UnaryOp, provenance_to_location,
};
use archsig_lang::check::schema::ResolvedType;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// Missing スロットキー（map インデックスアクセス時は `map_key` で分離保持）。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SlotKey {
    pub snapshot: String,
    pub subject: String,
    pub field: String,
    pub map_key: Option<String>,
}

impl SlotKey {
    pub fn new(
        snapshot: impl Into<String>,
        subject: impl Into<String>,
        field: impl Into<String>,
    ) -> Self {
        Self {
            snapshot: snapshot.into(),
            subject: subject.into(),
            field: field.into(),
            map_key: None,
        }
    }

    pub fn with_map_key(
        snapshot: impl Into<String>,
        subject: impl Into<String>,
        field: impl Into<String>,
        map_key: impl Into<String>,
    ) -> Self {
        Self {
            snapshot: snapshot.into(),
            subject: subject.into(),
            field: field.into(),
            map_key: Some(map_key.into()),
        }
    }

    pub fn display_field(&self) -> String {
        match &self.map_key {
            Some(key) => format!("{}[{key}]", self.field),
            None => self.field.clone(),
        }
    }

    pub fn from_display_field(
        snapshot: impl Into<String>,
        subject: impl Into<String>,
        display_field: &str,
    ) -> Self {
        if let Some(open) = display_field.find('[')
            && let Some(stripped) = display_field.strip_suffix(']')
            && open > 0
        {
            Self::with_map_key(
                snapshot,
                subject,
                &display_field[..open],
                &stripped[open + 1..],
            )
        } else {
            Self::new(snapshot, subject, display_field)
        }
    }
}

/// 三値・欠測分離評価値。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum EvalVal {
    Known(IrValue),
    Unknown { missing_slots: BTreeSet<SlotKey> },
}

impl EvalVal {
    pub fn into_ir_value(self) -> Option<IrValue> {
        match self {
            EvalVal::Known(v) => Some(v),
            EvalVal::Unknown { .. } => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            EvalVal::Known(IrValue::Bool(b)) => Some(*b),
            _ => None,
        }
    }

    pub fn missing_slots(&self) -> BTreeSet<SlotKey> {
        match self {
            EvalVal::Unknown { missing_slots } => missing_slots.clone(),
            _ => BTreeSet::new(),
        }
    }
}

/// 評価時に参照した実績の由来追跡。
#[derive(Clone, Debug, Default)]
pub struct EvalTrace {
    pub accessed_provenances: BTreeSet<ProvenanceRef>,
}

impl EvalTrace {
    pub fn record(&mut self, prov: &ProvenanceRef) {
        self.accessed_provenances.insert(prov.clone());
    }

    pub fn to_locations(&self) -> Vec<SourceLocation> {
        self.accessed_provenances
            .iter()
            .filter_map(provenance_to_location)
            .collect()
    }
}

/// スキーマ型に従って `ArchMap` 側の整数リテラルを `Q`（または構造内）へ正規化する。
pub fn normalize_value_for_type(val: &IrValue, ty: &ResolvedType) -> IrValue {
    match (val, ty) {
        (IrValue::Int(n), ResolvedType::Q) => IrValue::Rat(IrRat::from_int(n.clone())),
        (IrValue::Int(n), ResolvedType::Fp(p)) => {
            let value = if p.is_zero() {
                n.clone()
            } else {
                n.mod_floor(&BigInt::from(p.clone()))
            };
            IrValue::Fp {
                value,
                modulus: p.clone(),
            }
        }
        (IrValue::Fp { value, modulus }, ResolvedType::Fp(p)) if modulus == p => {
            let norm = if p.is_zero() {
                value.clone()
            } else {
                value.mod_floor(&BigInt::from(p.clone()))
            };
            IrValue::Fp {
                value: norm,
                modulus: p.clone(),
            }
        }
        (IrValue::Some(inner), ResolvedType::Option(inner_ty)) => {
            IrValue::Some(Box::new(normalize_value_for_type(inner, inner_ty)))
        }
        (IrValue::Tuple(vs), ResolvedType::Tuple(ts)) if vs.len() == ts.len() => IrValue::Tuple(
            vs.iter()
                .zip(ts.iter())
                .map(|(v, t)| normalize_value_for_type(v, t))
                .collect(),
        ),
        (IrValue::List(vs), ResolvedType::List(t)) => {
            IrValue::List(vs.iter().map(|v| normalize_value_for_type(v, t)).collect())
        }
        (IrValue::Set(vs), ResolvedType::Set(t)) => {
            let mut norm: Vec<IrValue> =
                vs.iter().map(|v| normalize_value_for_type(v, t)).collect();
            norm.sort();
            norm.dedup();
            IrValue::Set(norm)
        }
        (IrValue::Map(ps), ResolvedType::Map(kt, vt)) => {
            let mut norm: Vec<(IrValue, IrValue)> = ps
                .iter()
                .map(|(k, v)| {
                    (
                        normalize_value_for_type(k, kt),
                        normalize_value_for_type(v, vt),
                    )
                })
                .collect();
            norm.sort();
            IrValue::Map(norm)
        }
        _ => val.clone(),
    }
}

pub fn eval_unary(op: UnaryOp, val: EvalVal) -> EvalResult<EvalVal> {
    let v = match val {
        EvalVal::Unknown { missing_slots } => return Ok(EvalVal::Unknown { missing_slots }),
        EvalVal::Known(v) => v,
    };
    match (op, v) {
        (UnaryOp::Not, IrValue::Bool(b)) => Ok(EvalVal::Known(IrValue::Bool(!b))),
        (UnaryOp::Neg, IrValue::Int(n)) => Ok(EvalVal::Known(IrValue::Int(-n))),
        (UnaryOp::Neg, IrValue::Rat(r)) => {
            let (num, den) = r.into_parts();
            Ok(EvalVal::Known(IrValue::Rat(
                IrRat::try_new(-num, den)
                    .ok_or_else(|| EvalError::invalid("zero denominator in rational"))?,
            )))
        }
        (UnaryOp::Neg, IrValue::Fp { value, modulus }) => {
            let neg = (-value).mod_floor(&BigInt::from(modulus.clone()));
            Ok(EvalVal::Known(IrValue::Fp {
                value: neg,
                modulus,
            }))
        }
        _ => Err(EvalError::invalid("type error in unary op")),
    }
}

fn check_eval_control(control: Option<&Control>, detail: &str) -> EvalResult<()> {
    if let Some(ctl) = control
        && let Err(signal) = ctl.checkpoint(Checkpoint::Expression)
    {
        return Err(EvalError::interrupted(signal, detail.to_owned()));
    }
    Ok(())
}

fn pow_bigint_checked(
    base: BigInt,
    mut exp: u32,
    max_bigint_bits: u64,
    control: Option<&Control>,
) -> EvalResult<BigInt> {
    check_eval_control(control, "pow bigint interrupted")?;
    if base.bits() > max_bigint_bits {
        return Err(EvalError::resource_limit(
            ResourceLimitInfo::new("max_bigint_bits", max_bigint_bits, base.bits()),
            format!(
                "pow base bit length {} exceeds max_bigint_bits ({max_bigint_bits})",
                base.bits()
            ),
        ));
    }
    if exp == 0 || base.is_one() {
        return Ok(BigInt::one());
    }
    if base.is_zero() {
        return Ok(BigInt::zero());
    }
    if base == BigInt::from(-1) {
        return Ok(if exp & 1 == 1 { base } else { BigInt::one() });
    }
    if base.bits() >= 2 {
        let lower_bits = (base.bits() - 1).saturating_mul(u64::from(exp));
        if lower_bits > max_bigint_bits {
            return Err(EvalError::resource_limit(
                ResourceLimitInfo::new("max_bigint_bits", max_bigint_bits, lower_bits),
                format!(
                    "pow result bit length >= {lower_bits} exceeds max_bigint_bits ({max_bigint_bits})"
                ),
            ));
        }
    }
    let mut acc = BigInt::one();
    let mut cur = base;
    while exp > 0 {
        check_eval_control(control, "pow bigint interrupted")?;
        if exp & 1 == 1 {
            acc *= &cur;
            if acc.bits() > max_bigint_bits {
                return Err(EvalError::resource_limit(
                    ResourceLimitInfo::new("max_bigint_bits", max_bigint_bits, acc.bits()),
                    format!(
                        "pow result bit length {} exceeds max_bigint_bits ({max_bigint_bits})",
                        acc.bits()
                    ),
                ));
            }
        }
        exp >>= 1;
        if exp > 0 {
            cur = &cur * &cur;
            if cur.bits() > max_bigint_bits {
                return Err(EvalError::resource_limit(
                    ResourceLimitInfo::new("max_bigint_bits", max_bigint_bits, cur.bits()),
                    format!(
                        "pow intermediate bit length {} exceeds max_bigint_bits ({max_bigint_bits})",
                        cur.bits()
                    ),
                ));
            }
        }
    }
    Ok(acc)
}

pub fn eval_pow(
    val: EvalVal,
    exp: u32,
    max_bigint_bits: u64,
    control: Option<&Control>,
) -> EvalResult<EvalVal> {
    check_eval_control(control, "eval_pow interrupted")?;
    match val {
        EvalVal::Unknown { missing_slots } => Ok(EvalVal::Unknown { missing_slots }),
        EvalVal::Known(IrValue::Int(n)) => Ok(EvalVal::Known(IrValue::Int(pow_bigint_checked(
            n,
            exp,
            max_bigint_bits,
            control,
        )?))),
        EvalVal::Known(IrValue::Rat(r)) => {
            let (r_num, r_den) = r.into_parts();
            let num = pow_bigint_checked(r_num, exp, max_bigint_bits, control)?;
            let den = pow_bigint_checked(r_den, exp, max_bigint_bits, control)?;
            Ok(EvalVal::Known(IrValue::Rat(
                IrRat::try_new(num, den)
                    .ok_or_else(|| EvalError::invalid("zero denominator in rational"))?,
            )))
        }
        EvalVal::Known(IrValue::Fp { value, modulus }) => {
            if modulus.bits() > max_bigint_bits {
                return Err(EvalError::resource_limit(
                    ResourceLimitInfo::new("max_bigint_bits", max_bigint_bits, modulus.bits()),
                    format!(
                        "Fp modulus bit length {} exceeds max_bigint_bits ({max_bigint_bits})",
                        modulus.bits()
                    ),
                ));
            }
            let m = BigInt::from(modulus.clone());
            let mut acc = BigInt::from(1);
            let mut base = value.mod_floor(&m);
            let mut e = exp;
            while e > 0 {
                check_eval_control(control, "eval_pow Fp interrupted")?;
                if e & 1 == 1 {
                    acc = (acc * &base).mod_floor(&m);
                }
                e >>= 1;
                if e > 0 {
                    base = (&base * &base).mod_floor(&m);
                }
            }
            Ok(EvalVal::Known(IrValue::Fp {
                value: acc,
                modulus,
            }))
        }
        _ => Err(EvalError::invalid("type error in pow")),
    }
}

pub fn eval_rem(val: EvalVal, modulus: &BigUint) -> EvalResult<EvalVal> {
    let m = BigInt::from(modulus.clone());
    match val {
        EvalVal::Unknown { missing_slots } => Ok(EvalVal::Unknown { missing_slots }),
        EvalVal::Known(IrValue::Int(n)) => Ok(EvalVal::Known(IrValue::Int(n.mod_floor(&m)))),
        _ => Err(EvalError::invalid("`rem` requires Z value")),
    }
}

fn check_bigint_bits(n: &BigInt, max_bits: u64, op_desc: &str) -> EvalResult<()> {
    let bits = n.bits();
    if bits > max_bits {
        return Err(EvalError::resource_limit(
            ResourceLimitInfo::new("max_bigint_bits", max_bits, bits),
            format!("{op_desc} bit-length ({bits}) exceeds max_bigint_bits={max_bits}"),
        ));
    }
    Ok(())
}

fn check_mul_bits_bound(a: &BigInt, b: &BigInt, max_bits: u64, op_desc: &str) -> EvalResult<()> {
    if !a.is_zero() && !b.is_zero() {
        let lower = a.bits().saturating_add(b.bits()).saturating_sub(1);
        if lower > max_bits {
            return Err(EvalError::resource_limit(
                ResourceLimitInfo::new("max_bigint_bits", max_bits, lower),
                format!(
                    "{op_desc} product bit-length (>={lower}) exceeds max_bigint_bits={max_bits}"
                ),
            ));
        }
    }
    Ok(())
}

fn checked_rat_add(a: &IrRat, b: &IrRat, max_bits: u64, op_desc: &str) -> EvalResult<IrRat> {
    check_mul_bits_bound(a.num(), b.den(), max_bits, op_desc)?;
    check_mul_bits_bound(b.num(), a.den(), max_bits, op_desc)?;
    check_mul_bits_bound(a.den(), b.den(), max_bits, op_desc)?;
    let num = a.num() * b.den() + b.num() * a.den();
    let den = a.den() * b.den();
    check_bigint_bits(&num, max_bits, op_desc)?;
    check_bigint_bits(&den, max_bits, op_desc)?;
    IrRat::try_new(num, den).ok_or_else(|| EvalError::invalid("zero denominator in rational"))
}

fn checked_rat_sub(a: &IrRat, b: &IrRat, max_bits: u64, op_desc: &str) -> EvalResult<IrRat> {
    check_mul_bits_bound(a.num(), b.den(), max_bits, op_desc)?;
    check_mul_bits_bound(b.num(), a.den(), max_bits, op_desc)?;
    check_mul_bits_bound(a.den(), b.den(), max_bits, op_desc)?;
    let num = a.num() * b.den() - b.num() * a.den();
    let den = a.den() * b.den();
    check_bigint_bits(&num, max_bits, op_desc)?;
    check_bigint_bits(&den, max_bits, op_desc)?;
    IrRat::try_new(num, den).ok_or_else(|| EvalError::invalid("zero denominator in rational"))
}

fn checked_rat_mul(a: &IrRat, b: &IrRat, max_bits: u64, op_desc: &str) -> EvalResult<IrRat> {
    check_mul_bits_bound(a.num(), b.num(), max_bits, op_desc)?;
    check_mul_bits_bound(a.den(), b.den(), max_bits, op_desc)?;
    let num = a.num() * b.num();
    let den = a.den() * b.den();
    check_bigint_bits(&num, max_bits, op_desc)?;
    check_bigint_bits(&den, max_bits, op_desc)?;
    IrRat::try_new(num, den).ok_or_else(|| EvalError::invalid("zero denominator in rational"))
}

pub fn eval_sum(val: EvalVal) -> EvalResult<EvalVal> {
    eval_sum_typed(val, None)
}

pub fn eval_sum_typed(val: EvalVal, expected_ty: Option<&ResolvedType>) -> EvalResult<EvalVal> {
    eval_sum_typed_with_limit(
        val,
        expected_ty,
        archsig_common::limits::DEFAULT_MAX_BIGINT_BITS,
    )
}

pub fn eval_sum_typed_with_limit(
    val: EvalVal,
    expected_ty: Option<&ResolvedType>,
    max_bigint_bits: u64,
) -> EvalResult<EvalVal> {
    let items = match val {
        EvalVal::Unknown { missing_slots } => return Ok(EvalVal::Unknown { missing_slots }),
        EvalVal::Known(IrValue::List(xs) | IrValue::Set(xs)) => xs,
        _ => return Err(EvalError::invalid("`sum` requires List or Set")),
    };
    if items.is_empty() {
        return Ok(match expected_ty {
            Some(ResolvedType::Q) => EvalVal::Known(IrValue::Rat(IrRat::from_int(BigInt::zero()))),
            Some(ResolvedType::Fp(p)) => EvalVal::Known(IrValue::Fp {
                value: BigInt::zero(),
                modulus: p.clone(),
            }),
            _ => EvalVal::Known(IrValue::Int(BigInt::zero())),
        });
    }
    let mut iter = items.into_iter();
    let first = iter
        .next()
        .ok_or_else(|| EvalError::invalid("empty sum iterator"))?;
    match &first {
        IrValue::Int(n) => check_bigint_bits(n, max_bigint_bits, "`sum` element")?,
        IrValue::Rat(r) => {
            check_bigint_bits(r.num(), max_bigint_bits, "`sum` rational numerator")?;
            check_bigint_bits(r.den(), max_bigint_bits, "`sum` rational denominator")?;
        }
        _ => {}
    }
    let mut acc = first;
    for item in iter {
        acc = match (acc, item) {
            (IrValue::Int(a), IrValue::Int(b)) => {
                check_bigint_bits(&b, max_bigint_bits, "`sum` element")?;
                let s = a + b;
                check_bigint_bits(&s, max_bigint_bits, "`sum` integer addition")?;
                IrValue::Int(s)
            }
            (IrValue::Rat(a), IrValue::Rat(b)) => IrValue::Rat(checked_rat_add(
                &a,
                &b,
                max_bigint_bits,
                "`sum` rational addition",
            )?),
            (
                IrValue::Fp {
                    value: a,
                    modulus: ma,
                },
                IrValue::Fp {
                    value: b,
                    modulus: mb,
                },
            ) if ma == mb => {
                let v = (a + b).mod_floor(&BigInt::from(ma.clone()));
                IrValue::Fp {
                    value: v,
                    modulus: ma,
                }
            }
            _ => return Err(EvalError::invalid("mismatched scalar domains inside `sum`")),
        };
    }
    Ok(EvalVal::Known(acc))
}

fn align_known_pair(lhs: EvalVal, rhs: EvalVal) -> Result<(IrValue, IrValue), BTreeSet<SlotKey>> {
    match (lhs, rhs) {
        (
            EvalVal::Unknown {
                missing_slots: mut a,
            },
            EvalVal::Unknown { missing_slots: b },
        ) => {
            a.extend(b);
            Err(a)
        }
        (EvalVal::Unknown { missing_slots }, _) | (_, EvalVal::Unknown { missing_slots }) => {
            Err(missing_slots)
        }
        (EvalVal::Known(l), EvalVal::Known(r)) => Ok((l, r)),
    }
}

pub fn eval_binary_eager(op: BinaryOp, lhs: EvalVal, rhs: EvalVal) -> EvalResult<EvalVal> {
    eval_binary_eager_with_limit(
        op,
        lhs,
        rhs,
        archsig_common::limits::DEFAULT_MAX_BIGINT_BITS,
    )
}

pub fn eval_binary_eager_with_limit(
    op: BinaryOp,
    lhs: EvalVal,
    rhs: EvalVal,
    max_bigint_bits: u64,
) -> EvalResult<EvalVal> {
    let (l, r) = match align_known_pair(lhs, rhs) {
        Ok(pair) => pair,
        Err(missing_slots) => return Ok(EvalVal::Unknown { missing_slots }),
    };
    match op {
        BinaryOp::Eq => Ok(EvalVal::Known(IrValue::Bool(values_equal(&l, &r)))),
        BinaryOp::NotEq => Ok(EvalVal::Known(IrValue::Bool(!values_equal(&l, &r)))),
        BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
            let ord = compare_scalars(&l, &r, max_bigint_bits)?;
            let b = match op {
                BinaryOp::Lt => ord.is_lt(),
                BinaryOp::LtEq => ord.is_le(),
                BinaryOp::Gt => ord.is_gt(),
                BinaryOp::GtEq => ord.is_ge(),
                _ => false,
            };
            Ok(EvalVal::Known(IrValue::Bool(b)))
        }
        BinaryOp::In => {
            let found = match r {
                IrValue::List(xs) | IrValue::Set(xs) => xs.iter().any(|x| values_equal(&l, x)),
                IrValue::Map(ps) => ps.iter().any(|(k, _)| values_equal(&l, k)),
                _ => {
                    return Err(EvalError::invalid(
                        "right-hand side of `in` must be collection",
                    ));
                }
            };
            Ok(EvalVal::Known(IrValue::Bool(found)))
        }
        BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => arith_binary(op, l, r, max_bigint_bits),
        BinaryOp::And | BinaryOp::Or | BinaryOp::Implies => Err(EvalError::invalid(
            "boolean ops must use short-circuit helper",
        )),
    }
}

fn arith_binary(op: BinaryOp, l: IrValue, r: IrValue, max_bigint_bits: u64) -> EvalResult<EvalVal> {
    match (l, r) {
        (IrValue::Int(a), IrValue::Int(b)) => {
            let v = match op {
                BinaryOp::Add => {
                    check_bigint_bits(&a, max_bigint_bits, "integer addition")?;
                    check_bigint_bits(&b, max_bigint_bits, "integer addition")?;
                    let s = a + b;
                    check_bigint_bits(&s, max_bigint_bits, "integer addition")?;
                    s
                }
                BinaryOp::Sub => {
                    check_bigint_bits(&a, max_bigint_bits, "integer subtraction")?;
                    check_bigint_bits(&b, max_bigint_bits, "integer subtraction")?;
                    let s = a - b;
                    check_bigint_bits(&s, max_bigint_bits, "integer subtraction")?;
                    s
                }
                BinaryOp::Mul => {
                    check_mul_bits_bound(&a, &b, max_bigint_bits, "integer multiplication")?;
                    let p = a * b;
                    check_bigint_bits(&p, max_bigint_bits, "integer multiplication")?;
                    p
                }
                _ => return Err(EvalError::invalid("unexpected arith op")),
            };
            Ok(EvalVal::Known(IrValue::Int(v)))
        }
        (IrValue::Rat(a), IrValue::Rat(b)) => {
            let res = match op {
                BinaryOp::Add => checked_rat_add(&a, &b, max_bigint_bits, "rational addition")?,
                BinaryOp::Sub => checked_rat_sub(&a, &b, max_bigint_bits, "rational subtraction")?,
                BinaryOp::Mul => {
                    checked_rat_mul(&a, &b, max_bigint_bits, "rational multiplication")?
                }
                _ => return Err(EvalError::invalid("unexpected arith op")),
            };
            Ok(EvalVal::Known(IrValue::Rat(res)))
        }
        (
            IrValue::Fp {
                value: a,
                modulus: ma,
            },
            IrValue::Fp {
                value: b,
                modulus: mb,
            },
        ) if ma == mb => {
            let m = BigInt::from(ma.clone());
            let v = match op {
                BinaryOp::Add => (a + b).mod_floor(&m),
                BinaryOp::Sub => (a - b).mod_floor(&m),
                BinaryOp::Mul => (a * b).mod_floor(&m),
                _ => return Err(EvalError::invalid("unexpected arith op")),
            };
            Ok(EvalVal::Known(IrValue::Fp {
                value: v,
                modulus: ma,
            }))
        }
        (a, b) => Err(EvalError::invalid(format!(
            "scalar ring mismatch in arithmetic: `{a:?}` vs `{b:?}`"
        ))),
    }
}

fn compare_scalars(
    l: &IrValue,
    r: &IrValue,
    max_bigint_bits: u64,
) -> EvalResult<std::cmp::Ordering> {
    match (l, r) {
        (IrValue::Int(a), IrValue::Int(b)) => Ok(a.cmp(b)),
        (IrValue::Rat(a), IrValue::Rat(b)) => {
            check_mul_bits_bound(a.num(), b.den(), max_bigint_bits, "rational comparison")?;
            check_mul_bits_bound(b.num(), a.den(), max_bigint_bits, "rational comparison")?;
            let lhs = a.num() * b.den();
            let rhs = b.num() * a.den();
            Ok(lhs.cmp(&rhs))
        }
        (a, b) => Err(EvalError::invalid(format!(
            "ordered comparison requires matching Z or Q, found `{a:?}` vs `{b:?}`"
        ))),
    }
}

pub fn values_equal(l: &IrValue, r: &IrValue) -> bool {
    match (l, r) {
        (IrValue::Some(a), IrValue::Some(b)) => values_equal(a, b),
        (IrValue::Tuple(a), IrValue::Tuple(b)) | (IrValue::List(a), IrValue::List(b)) => {
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| values_equal(x, y))
        }
        (IrValue::Set(a), IrValue::Set(b)) => {
            a.len() == b.len() && a.iter().all(|x| b.iter().any(|y| values_equal(x, y)))
        }
        (IrValue::Map(a), IrValue::Map(b)) => {
            a.len() == b.len()
                && a.iter().all(|(ka, va)| {
                    b.iter()
                        .any(|(kb, vb)| values_equal(ka, kb) && values_equal(va, vb))
                })
        }
        (IrValue::Ctor { path: pa, args: aa }, IrValue::Ctor { path: pb, args: ab }) => {
            let same_path =
                pa == pb || pa.ends_with(&format!(".{pb}")) || pb.ends_with(&format!(".{pa}"));
            same_path
                && aa.len() == ab.len()
                && aa.iter().zip(ab.iter()).all(|(x, y)| values_equal(x, y))
        }
        (
            IrValue::Fp {
                value: a,
                modulus: ma,
            },
            IrValue::Fp {
                value: b,
                modulus: mb,
            },
        ) if ma == mb => {
            let m = BigInt::from(ma.clone());
            a.mod_floor(&m) == b.mod_floor(&m)
        }
        _ => l == r,
    }
}

pub fn match_pattern(
    pat: &TypedPattern,
    val: &IrValue,
    binds: &mut BTreeMap<String, EvalVal>,
) -> bool {
    match &pat.kind {
        TypedPatternKind::Wildcard => true,
        TypedPatternKind::Var(name) => {
            binds.insert(name.clone(), EvalVal::Known(val.clone()));
            true
        }
        TypedPatternKind::Unit => matches!(val, IrValue::Unit),
        TypedPatternKind::Bool(b) => matches!(val, IrValue::Bool(v) if v == b),
        TypedPatternKind::String(s) => matches!(val, IrValue::Str(v) if v == s),
        TypedPatternKind::Int(n) => match val {
            IrValue::Int(v) => v == n,
            IrValue::Rat(r) => r.den() == &BigInt::from(1) && r.num() == n,
            _ => false,
        },
        TypedPatternKind::Rat { num, den } => {
            let Some(target) = IrRat::try_new(num.clone(), den.clone()) else {
                return false;
            };
            matches!(val, IrValue::Rat(r) if r == &target)
        }
        TypedPatternKind::Fp { value, modulus } => {
            let m = BigInt::from(modulus.clone());
            matches!(
                val,
                IrValue::Fp {
                    value: vval,
                    modulus: vmod
                } if vmod == modulus && vval.mod_floor(&m) == value.mod_floor(&m)
            )
        }
        TypedPatternKind::None => matches!(val, IrValue::None),
        TypedPatternKind::Some(inner_pat) => match val {
            IrValue::Some(inner_val) => match_pattern(inner_pat, inner_val, binds),
            _ => false,
        },
        TypedPatternKind::Tuple(ps) => match val {
            IrValue::Tuple(vs) if ps.len() == vs.len() => ps
                .iter()
                .zip(vs.iter())
                .all(|(p, v)| match_pattern(p, v, binds)),
            _ => false,
        },
        TypedPatternKind::Ctor {
            ctor_qname,
            ctor_short,
            args,
            ..
        } => match val {
            IrValue::Ctor {
                path: vpath,
                args: vargs,
            } => {
                let same_path = vpath == ctor_qname
                    || vpath.ends_with(&format!(".{ctor_short}"))
                    || ctor_qname.ends_with(&format!(".{vpath}"));
                same_path
                    && args.len() == vargs.len()
                    && args
                        .iter()
                        .zip(vargs.iter())
                        .all(|(p, v)| match_pattern(p, v, binds))
            }
            _ => false,
        },
    }
}

/// デバッグ・報告用の決定論的 `IrValue` 文字列表現。
pub fn format_ir_value(val: &IrValue) -> String {
    match val {
        IrValue::Unit => "unit".to_owned(),
        IrValue::Bool(b) => b.to_string(),
        IrValue::Str(s) => format!("{s:?}"),
        IrValue::Int(n) => n.to_string(),
        IrValue::Rat(r) => r.to_display_string(),
        IrValue::Fp { value, modulus } => format!("{value} mod {modulus}"),
        IrValue::SubjectRef { snapshot, subject } => format!("@{snapshot}/{subject}"),
        IrValue::SelfSubjectRef(subject) => subject.clone(),
        IrValue::Ident(s) => s.clone(),
        IrValue::None => "none".to_owned(),
        IrValue::Some(inner) => format!("some({})", format_ir_value(inner)),
        IrValue::Tuple(xs) => format!(
            "({})",
            xs.iter()
                .map(format_ir_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        IrValue::List(xs) => format!(
            "[{}]",
            xs.iter()
                .map(format_ir_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        IrValue::Set(xs) => format!(
            "{{{}}}",
            xs.iter()
                .map(format_ir_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        IrValue::Map(ps) => format!(
            "{{{}}}",
            ps.iter()
                .map(|(k, v)| format!("{}: {}", format_ir_value(k), format_ir_value(v)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        IrValue::Ctor { path, args } if args.is_empty() => path.clone(),
        IrValue::Ctor { path, args } => format!(
            "{path}({})",
            args.iter()
                .map(format_ir_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        IrValue::Fn {
            params, body_repr, ..
        } => format!("fn({}) => {body_repr}", params.join(", ")),
    }
}
