//! ArchMap 検査済み表（`crate::archmap::*`）および値型の `ControlledEq` 実装。
//!
//! `comparison.rs` の肥大化を避け、全フィールド比較を `Checkpoint::TableComparison` と
//! `stacker::maybe_grow`（`Comparison::eq` 経由）で中断可能かつスタック安全に照合する。

use super::BundleError;
use super::comparison::{Comparison, ControlledEq};

impl ControlledEq for crate::archmap::Source {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.uri, &other.uri)?;
        c.eq(&self.revision, &other.revision)?;
        c.eq(&self.digest, &other.digest)?;
        Ok(())
    }
}
impl ControlledEq for crate::archmap::SourceLocation {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.source, &other.source)?;
        c.eq(&self.path, &other.path)?;
        c.eq(&self.span, &other.span)?;
        Ok(())
    }
}
impl ControlledEq for crate::archmap::Origin {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.mode, &other.mode)?;
        c.eq(&self.method, &other.method)?;
        c.eq(&self.kind, &other.kind)?;
        c.eq(&self.locations, &other.locations)?;
        c.eq(&self.note, &other.note)?;
        Ok(())
    }
}
impl ControlledEq for crate::archmap::Field {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.ty, &other.ty)?;
        c.eq(&self.slot, &other.slot)?;
        Ok(())
    }
}
impl ControlledEq for crate::archmap::Subject {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.snapshot, &other.snapshot)?;
        c.eq(&self.id, &other.id)?;
        c.eq(&self.ty, &other.ty)?;
        c.eq(&self.origin, &other.origin)?;
        c.eq(&self.fields, &other.fields)?;
        c.eq(&self.pointer, &other.pointer)?;
        Ok(())
    }
}
impl ControlledEq for crate::archmap::Snapshot {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.origin, &other.origin)?;
        c.eq(&self.subjects, &other.subjects)?;
        Ok(())
    }
}
impl ControlledEq for crate::archmap::CandidateAtom {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.subject, &other.subject)?;
        c.eq(&self.field, &other.field)?;
        c.eq(&self.origin, &other.origin)?;
        c.eq(&self.value, &other.value)?;
        c.eq(&self.cost, &other.cost)?;
        c.eq(&self.pointer, &other.pointer)?;
        Ok(())
    }
}
impl ControlledEq for crate::archmap::CheckedArchMap {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.bytes_digest, &other.bytes_digest)?;
        c.eq(&self.model_digest, &other.model_digest)?;
        c.eq(&self.vocabularies, &other.vocabularies)?;
        c.eq(&self.sources, &other.sources)?;
        c.eq(&self.origins, &other.origins)?;
        c.eq(&self.snapshots, &other.snapshots)?;
        c.eq(&self.candidates, &other.candidates)?;
        Ok(())
    }
}
impl ControlledEq for crate::archmap::Slot {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (
                Self::Known {
                    atom: a0,
                    origin: a1,
                    value: a2,
                    pointer: a3,
                },
                Self::Known {
                    atom: b0,
                    origin: b1,
                    value: b2,
                    pointer: b3,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                c.eq(a3, b3)?;
                Ok(())
            }
            (Self::Missing, Self::Missing) => Ok(()),
            _ => c.mismatch(),
        }
    }
}
impl ControlledEq for crate::archmap::value::Value {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (Self::Unit, Self::Unit) => Ok(()),
            (Self::Bool(a0), Self::Bool(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Z(a0), Self::Z(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Q(a0, a1), Self::Q(b0, b1)) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (Self::Fp(a0), Self::Fp(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Text(a0), Self::Text(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (
                Self::Ref {
                    snapshot: a0,
                    subject: a1,
                },
                Self::Ref {
                    snapshot: b0,
                    subject: b1,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (Self::Tuple(a0), Self::Tuple(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::List(a0), Self::List(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Set(a0), Self::Set(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Option(a0), Self::Option(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (
                Self::Data {
                    constructor: a0,
                    args: a1,
                },
                Self::Data {
                    constructor: b0,
                    args: b1,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (Self::Map(a0), Self::Map(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Term(a0), Self::Term(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            _ => c.mismatch(),
        }
    }
}
// TermValue の既存 PartialEq と同じく、検査済み補助 arena は等値に含めない。
impl ControlledEq for crate::archmap::value::TermValue {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.params, &other.params)?;
        c.eq(&self.body, &other.body)?;
        Ok(())
    }
}
