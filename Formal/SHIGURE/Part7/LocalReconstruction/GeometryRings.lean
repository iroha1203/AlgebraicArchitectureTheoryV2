import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows
import Mathlib.Algebra.Ring.Ext
import Mathlib.Algebra.Ring.MinimalAxioms

/-! # Coefficients and observable rings from primitive entries (Example 22.2b)

## Implementation notes

A carrier initially has no operations or instances. Five independent
graphs and the equations for a commutative ring determine an actual
`CommRing`. The extensionality theorem removes any choices in the
implementation of numerical scalar multiplication and powers. The same
tests on the four basic preserved operations yield arbitrary ring maps or,
when inverse graphs are retained, ring isomorphisms.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

/-- Raw ring-operation entries. -/
structure RingData (R : Type u) where
  /-- Additive identity. -/
  zero : R
  /-- Multiplicative identity. -/
  one : R
  /-- Additive inverse. -/
  negate : R → R
  /-- Addition. -/
  plus : R → R → R
  /-- Multiplication. -/
  times : R → R → R

namespace RingData

variable {R : Type u}

/-- Minimal ring equations, stated without a ring structure. -/
structure Valid (d : RingData R) : Prop where
  /-- Associativity of addition. -/
  add_assoc : ∀ a b c, d.plus (d.plus a b) c = d.plus a (d.plus b c)
  /-- Additive unit. -/
  zero_add : ∀ a, d.plus d.zero a = a
  /-- Additive inverse equation. -/
  neg_add : ∀ a, d.plus (d.negate a) a = d.zero
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ a b c, d.times (d.times a b) c = d.times a (d.times b c)
  /-- Commutativity of multiplication. -/
  mul_comm : ∀ a b, d.times a b = d.times b a
  /-- Multiplicative unit. -/
  one_mul : ∀ a, d.times d.one a = a
  /-- Distributivity. -/
  distrib : ∀ a b c, d.times a (d.plus b c) = d.plus (d.times a b) (d.times a c)

/-- Exactly these equations recover a commutative ring. -/
def ringEquiv (R : Type u) : {d : RingData R // d.Valid} ≃ CommRing R where
  toFun t := by
    letI : Add R := ⟨t.val.plus⟩
    letI : Mul R := ⟨t.val.times⟩
    letI : Neg R := ⟨t.val.negate⟩
    letI : Zero R := ⟨t.val.zero⟩
    letI : One R := ⟨t.val.one⟩
    exact CommRing.ofMinimalAxioms t.property.add_assoc t.property.zero_add t.property.neg_add
      t.property.mul_assoc t.property.mul_comm t.property.one_mul t.property.distrib
  invFun r := by
    letI := r
    exact ⟨⟨0, 1, Neg.neg, (· + ·), (· * ·)⟩, add_assoc, zero_add, neg_add_cancel,
      mul_assoc, mul_comm, one_mul, mul_add⟩
  left_inv _ := rfl
  right_inv _ := CommRing.ext rfl rfl

/-- Nullary, unary and binary queries with no algebraic conditions. -/
def entries (R : Type u) : Rows (RingData R) :=
  ((Rows.point R).pair ((Rows.point R).pair ((Rows.graph R R).pair
    ((Rows.graph (R × R) R).pair (Rows.graph (R × R) R))))).pack
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1,
        fun x y => p.2.2.2.1 (x, y), fun x y => p.2.2.2.2 (x, y)⟩
      invFun := fun d => (d.zero, d.one, d.negate, fun p => d.plus p.1 p.2,
        fun p => d.times p.1 p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Reconstruction on a named carrier, applied to the coefficients and to each context. -/
def rows (R : Type u) : Rows (CommRing R) :=
  ((entries R).check Valid).pack (ringEquiv R)

/-- A genuine ring gives valid primitive values on its original carrier. -/
theorem integral_valid :
    Valid (R := ℤ) ⟨0, 1, Neg.neg, (· + ·), (· * ·)⟩ :=
  ((ringEquiv ℤ).symm inferInstance).property

/-- Changing just the selected unit to zero fails the singleton test at one. -/
theorem wrong_unit :
    ¬ Valid (R := ℤ) ⟨0, 0, Neg.neg, (· + ·), (· * ·)⟩ :=
  fun h => zero_ne_one ((zero_mul (1 : ℤ)).symm.trans (h.one_mul 1))

variable {S : Type v} [CommRing R] [CommRing S]

/-- Elementary equations on the values of one directed comparison. -/
structure Preserves (f : R → S) : Prop where
  /-- Preservation of zero. -/
  zero : f 0 = 0
  /-- Preservation of one. -/
  one : f 1 = 1
  /-- Preservation of addition. -/
  add : ∀ a b, f (a + b) = f a + f b
  /-- Preservation of multiplication. -/
  mul : ∀ a b, f (a * b) = f a * f b

/-- Coefficient comparisons and restriction maps may be noninvertible. -/
def hom (R : Type u) (S : Type v) [CommRing R] [CommRing S] : Rows (R →+* S) :=
  ((Rows.graph R S).check Preserves).pack
    { toFun := fun f =>
        { toFun := f.val
          map_zero' := f.property.zero
          map_one' := f.property.one
          map_add' := f.property.add
          map_mul' := f.property.mul }
      invFun := fun f => ⟨f, map_zero f, map_one f, map_add f, map_mul f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- An observable comparison has both graphs as well as the preservation tests. -/
def iso (R : Type u) (S : Type v) [CommRing R] [CommRing S] : Rows (R ≃+* S) :=
  ((Rows.bijection R S).check fun e => Preserves e).pack
    { toFun := fun e =>
        { toEquiv := e.val
          map_add' := e.property.add
          map_mul' := e.property.mul }
      invFun := fun e => ⟨e.toEquiv, map_zero e, map_one e, map_add e, map_mul e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Identity passes the directed test. -/
theorem id_preserves : Preserves (id : R → R) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A total graph can fail the coefficient condition even on an ordinary ring. -/
theorem zero_invalid : ¬ Preserves (fun _ : ℤ => (0 : ℤ)) := fun h => zero_ne_one h.one

end RingData

end SHIGURE.Reconstruction.Geometry
