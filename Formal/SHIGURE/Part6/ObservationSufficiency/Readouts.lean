import Formal.SHIGURE.Part1.OperationWords
import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization

/-! # Defined evaluation and forgetting a mark

Construction 20.1. The domain of an operation word is the graph domain
of Theorem 2.6. We keep the domain proof when selecting a state.

## Implementation notes

A mark is an element of a subset of the domain. A value obtained by
forgetting a mark must have been observed at some mark, even when the
target has only one element. This distinguishes empty fibers from
constant nonempty fibers without adding a default value.
-/

namespace SHIGURE.Query

universe u v w
variable {σ : Signature.{u}} {s t : σ.SortType} {O : Type v}
  {A A' : Structure σ}

/-- The value of (20.1) on the pointed input, before forgetting the state. -/
noncomputable def readWord (p : OperationWord σ s t) (A : Structure σ)
    (o : A.carrier t → O) (x : p.domain A) : O :=
  o ((p.eval A x.val).get x.property)

/-- Evaluate a word readout using any derivation of its graph value. -/
theorem readWord_eq {p : OperationWord σ s t} {x : p.domain A}
    {y : A.carrier t} (o : A.carrier t → O) (h : p.Evaluates A x.val y) :
    readWord p A o x = o y :=
  congrArg o (Part.mem_unique ((p.mem_eval_iff _ _ _).mpr (p.evaluates_get _ _ _))
    ((p.mem_eval_iff _ _ _).mpr h))

/-- Proposition 20.2 for a single word. The inputs may come from two
sections or from corresponding marks. The output can change coefficients. -/
theorem readWord_map (p : OperationWord σ s t) (h : StructureMap A A')
    {O' : Type w} (o : A.carrier t → O) (o' : A'.carrier t → O') (f : O → O')
    (comm : ∀ y, o' (h.onSort t y) = f (o y))
    (x : p.domain A) (x' : p.domain A') (e : h.onSort s x.val = x'.val) :
    readWord p A' o' x' = f (readWord p A o x) := by
  have hy := p.evaluates_map h (p.evaluates_get A x.val x.property)
  rw [e] at hy
  exact (readWord_eq o' hy).trans (comm _)

/-- A reading obtained from an actual mark and independent of that mark. -/
def Unmarked {M : Type u} (q : M → O) (b : O) : Prop :=
  b ∈ Set.range q ∧ ∀ x, q x = b

/-- Construction 20.1. A unique realized answer requires both an available
mark and constancy over every choice. -/
theorem unmarked_iff {M : Type u} (q : M → O) :
    (∃! b, Unmarked q b) ↔ Nonempty M ∧ ∀ x y, q x = q y := by
  constructor
  · rintro ⟨b, ⟨⟨x, -⟩, h⟩, -⟩
    exact ⟨⟨x⟩, fun y z => (h y).trans (h z).symm⟩
  · rintro ⟨⟨x⟩, h⟩
    exact ⟨q x, ⟨⟨x, rfl⟩, fun y => h y x⟩, fun _ hb => (hb.2 x).symm⟩

/-- The criterion on the image of the forgetful projection in §20.1. -/
theorem unmarked_on_image {M : Type u} (q : M → O) (hm : Nonempty M) :
    (∃! b, Unmarked q b) ↔ ∀ x y, q x = q y :=
  (unmarked_iff q).trans (and_iff_right hm)

/-- Forward transport of one mark already compares the two realized
common outputs. A bijection is only needed to transport the whole fiber. -/
theorem Unmarked.map {M : Type u} {M' : Type w} {O' : Type*} {q : M → O} {q' : M' → O'}
    {b : O} {b' : O'} (h : Unmarked q b) (h' : Unmarked q' b')
    (e : M → M') (f : O → O') (comm : ∀ x, q' (e x) = f (q x)) : b' = f b := by
  obtain ⟨x, hx⟩ := h.1
  exact (h'.2 (e x)).symm.trans ((comm x).trans (congrArg f hx))

end SHIGURE.Query
