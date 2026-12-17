import Formal.SHIGURE.Part4.Ariadne.PathPullDiscrete
import Formal.SHIGURE.Part4.Ariadne.PathCountObjects
import Formal.SHIGURE.Part4.Ariadne.PathCountAction

/-! # The ordinary pullback cannot recover the empty scope in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory

/-- Exactly one global repair when both edges are forbidden. -/
def emptyUnique : Unique (Repairs ∅) where
  default := baseRepair
  uniq _ := ((pairs ∅).trans nonePairs).injective (Subsingleton.elim _ _)

/-- The sole global repair has exactly one automorphism. The ordinary
pullback has three objects. Its discreteness is proved in `ordinaryEquivalence`. -/
theorem discrepancy :
    Nat.card (Repairs ∅) = 1 ∧ Nat.card Ordinary = 3 ∧
    Subsingleton (Aut baseRepair) :=
  ⟨object_counts.1, ordinary_card, by letI := autUnique ∅ baseRepair; infer_instance⟩

/-- An equivalence would lift the identity between the images of
different crossings, contradicting their distinct overlap translations. -/
theorem no_equivalence : IsEmpty (Ordinary ≌ Repairs ∅) := by
  constructor
  intro e
  letI := emptyUnique
  have h : e.functor.obj (crossing 0) = e.functor.obj (crossing 1) := Subsingleton.elim _ _
  exact distinct_crossings.false (e.functor.preimage (eqToHom h))

end SHIGURE.Ariadne.TwoStep
