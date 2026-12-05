//! `Builder` 内の既出 `Scalar` 参照を O(1) で引く索引と、wire 同値比較補助。

use super::Part;
use crate::observed::result::{Graph, NodeRef, Scalar, ValidationFailure};
use num_bigint::BigInt;
use std::collections::HashMap;

/// `Builder::parts` に追加された `Some(Scalar)` の初回出現位置を保持する索引。
/// プリミティブ型は O(1) ハッシュ引き、複合型は `Some(Scalar)` を持つ `Part` 添字のみ走査する。
#[derive(Debug, Default)]
pub(in crate::observed) struct ScalarIndex {
    z: HashMap<BigInt, NodeRef>,
    q: HashMap<(BigInt, BigInt), NodeRef>,
    fp: HashMap<(String, BigInt), NodeRef>,
    bools: [Option<NodeRef>; 2],
    text: HashMap<String, NodeRef>,
    unit: Option<NodeRef>,
    subject: HashMap<(String, String, String), NodeRef>,
    other: Vec<usize>,
}

impl ScalarIndex {
    pub(in crate::observed) fn record(
        &mut self,
        part_index: usize,
        node_ref: NodeRef,
        scalar: &Scalar,
    ) {
        match scalar {
            Scalar::Z(n) => {
                self.z.entry(n.clone()).or_insert(node_ref);
            }
            Scalar::Q(a, b) => {
                self.q.entry((a.clone(), b.clone())).or_insert(node_ref);
            }
            Scalar::Fp { modulus, value } => {
                self.fp
                    .entry((modulus.clone(), value.clone()))
                    .or_insert(node_ref);
            }
            Scalar::Bool(v) => {
                let slot = &mut self.bools[usize::from(*v)];
                if slot.is_none() {
                    *slot = Some(node_ref);
                }
            }
            Scalar::Text(s) => {
                self.text.entry(s.clone()).or_insert(node_ref);
            }
            Scalar::Unit => {
                if self.unit.is_none() {
                    self.unit = Some(node_ref);
                }
            }
            Scalar::Subject {
                snapshot,
                subject,
                entity,
            } => {
                self.subject
                    .entry((snapshot.clone(), subject.clone(), entity.clone()))
                    .or_insert(node_ref);
            }
            _ => self.other.push(part_index),
        }
    }

    pub(in crate::observed) fn lookup_z(
        &self,
        g: &Graph,
        value: &BigInt,
    ) -> Result<Option<NodeRef>, ValidationFailure> {
        g.tick()?;
        Ok(self.z.get(value).copied())
    }

    pub(in crate::observed) fn lookup(
        &self,
        parts: &[Part],
        base: usize,
        g: &Graph,
        scalar: &Scalar,
    ) -> Result<Option<NodeRef>, ValidationFailure> {
        g.tick()?;
        match scalar {
            Scalar::Z(n) => Ok(self.z.get(n).copied()),
            Scalar::Q(a, b) => Ok(self.q.get(&(a.clone(), b.clone())).copied()),
            Scalar::Fp { modulus, value } => {
                Ok(self.fp.get(&(modulus.clone(), value.clone())).copied())
            }
            Scalar::Bool(v) => Ok(self.bools[usize::from(*v)]),
            Scalar::Text(s) => Ok(self.text.get(s.as_str()).copied()),
            Scalar::Unit => Ok(self.unit),
            Scalar::Subject {
                snapshot,
                subject,
                entity,
            } => Ok(self
                .subject
                .get(&(snapshot.clone(), subject.clone(), entity.clone()))
                .copied()),
            _ => {
                for &index in &self.other {
                    g.tick()?;
                    if parts[index].scalar.as_ref() == Some(scalar) {
                        return Ok(Some(NodeRef(base + index)));
                    }
                }
                Ok(None)
            }
        }
    }
}

/// プリミティブ `Scalar` は内部に `Type::Path` を含まないため `retained_path_binding` を省略できる。
pub(in crate::observed) fn is_path_free_primitive(scalar: &Scalar) -> bool {
    matches!(
        scalar,
        Scalar::Z(_)
            | Scalar::Q(_, _)
            | Scalar::Fp { .. }
            | Scalar::Bool(_)
            | Scalar::Text(_)
            | Scalar::Unit
            | Scalar::Subject { .. }
    )
}

// Source reconstruction previously compared both Scalar's semantic Eq and its
// saved JSON. Set/Map Eq ignores order, but their public arrays preserve it.
// Compare the wire information directly, including nested arrays, without
// retaining or rebuilding JSON for the ordinary same-variant case.
pub(super) fn same_scalar_wire(a: &Scalar, b: &Scalar) -> bool {
    fn items(a: &[Scalar], b: &[Scalar]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same_scalar_wire(a, b))
    }
    use Scalar as S;
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || match (a, b) {
        (S::Map { pairs: a, .. }, S::Map { pairs: b, .. }) => {
            a.len() == b.len()
                && a.iter().zip(b).all(|((ak, av), (bk, bv))| {
                    same_scalar_wire(ak, bk) && same_scalar_wire(av, bv)
                })
        }
        (S::List { items: a, .. }, S::List { items: b, .. })
        | (S::Set { items: a, .. }, S::Set { items: b, .. })
        | (S::Tuple(a), S::Tuple(b)) => items(a, b),
        (S::Option { value: a, .. }, S::Option { value: b, .. }) => match (a, b) {
            (None, None) => true,
            (Some(a), Some(b)) => same_scalar_wire(a, b),
            _ => false,
        },
        (
            S::Data {
                constructor: ac,
                args: a,
                ..
            },
            S::Data {
                constructor: bc,
                args: b,
                ..
            },
        ) => ac.short() == bc.short() && items(a, b),
        (S::Term(a), S::Term(b)) => {
            a.body == b.body
                && a.params.len() == b.params.len()
                && a.params
                    .iter()
                    .zip(&b.params)
                    .all(|((a, _), (b, _))| a == b)
        }
        (
            S::Subject {
                snapshot: a,
                subject: b,
                ..
            },
            S::Subject {
                snapshot: c,
                subject: d,
                ..
            },
        ) => a == c && b == d,
        (S::Fp { value: a, .. }, S::Fp { value: b, .. }) => a == b,
        (S::Unit, S::Unit) => true,
        (S::Text(a), S::Text(b)) => a == b,
        (S::Z(a), S::Z(b)) => a == b,
        (S::Q(a, b), S::Q(c, d)) => a == c && b == d,
        (S::Bool(a), S::Bool(b)) => a == b,
        // Path-containing bindings reuse an existing typed node before Part creation.
        (S::Path(a), S::Path(b)) => a == b,
        // Distinct Scalar variants can share JSON shapes. Preserve the old exact
        // predicate even for malformed mixed children, rather than tightening it.
        _ => a.wire() == b.wire(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::observed::build_result::Builder;
    use crate::observed::result::NodeType;
    use archsig_common::control::Control;
    use archsig_common::types::Type;

    #[test]
    fn scalar_index_preserves_first_occurrence_for_primitives_and_compounds() {
        let graph = Graph::new(&Control::unlimited());
        let mut b = Builder::new(&graph, 10);
        let z0 = b
            .scalar(
                NodeType::Value(Type::Z),
                "binding",
                Scalar::Z(0.into()),
                vec![],
            )
            .unwrap();
        let _z0_dup = b
            .scalar(
                NodeType::Value(Type::Z),
                "binding",
                Scalar::Z(0.into()),
                vec![],
            )
            .unwrap();
        let q1 = b
            .scalar(
                NodeType::Value(Type::Q),
                "binding",
                Scalar::Q(3.into(), 2.into()),
                vec![],
            )
            .unwrap();
        let fp1 = b
            .scalar(
                NodeType::Value(Type::Fp("5".into())),
                "binding",
                Scalar::Fp {
                    modulus: "5".into(),
                    value: 2.into(),
                },
                vec![],
            )
            .unwrap();
        let b_true = b
            .scalar(
                NodeType::Value(Type::Bool),
                "binding",
                Scalar::Bool(true),
                vec![],
            )
            .unwrap();
        let txt = b
            .scalar(
                NodeType::Value(Type::Text),
                "binding",
                Scalar::Text("hi".into()),
                vec![],
            )
            .unwrap();
        let unit = b
            .scalar(NodeType::Value(Type::Unit), "binding", Scalar::Unit, vec![])
            .unwrap();
        let tup = b
            .scalar(
                NodeType::Value(Type::Tuple(vec![Type::Z])),
                "binding",
                Scalar::Tuple(vec![Scalar::Z(7.into())]),
                vec![],
            )
            .unwrap();
        let _tup_dup = b
            .scalar(
                NodeType::Value(Type::Tuple(vec![Type::Z])),
                "binding",
                Scalar::Tuple(vec![Scalar::Z(7.into())]),
                vec![],
            )
            .unwrap();

        assert_eq!(b.find_z(&0.into()).unwrap(), Some(z0));
        assert_eq!(b.find_z(&99.into()).unwrap(), None);
        assert_eq!(
            b.find_scalar(&Scalar::Q(3.into(), 2.into())).unwrap(),
            Some(q1)
        );
        assert_eq!(
            b.find_scalar(&Scalar::Fp {
                modulus: "5".into(),
                value: 2.into(),
            })
            .unwrap(),
            Some(fp1)
        );
        assert_eq!(b.find_scalar(&Scalar::Bool(true)).unwrap(), Some(b_true));
        assert_eq!(b.find_scalar(&Scalar::Bool(false)).unwrap(), None);
        assert_eq!(
            b.find_scalar(&Scalar::Text("hi".into())).unwrap(),
            Some(txt)
        );
        assert_eq!(b.find_scalar(&Scalar::Unit).unwrap(), Some(unit));
        assert_eq!(
            b.find_scalar(&Scalar::Tuple(vec![Scalar::Z(7.into())]))
                .unwrap(),
            Some(tup)
        );
    }
}
