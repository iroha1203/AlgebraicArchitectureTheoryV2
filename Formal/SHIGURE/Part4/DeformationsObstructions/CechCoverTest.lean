import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverCoefficients

/-! # Empty and nonempty intersections in Theorem 12.5 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)

namespace Test

/-- Two distinct singletons give disjoint members. -/
def disjoint (i : Fin 2) : Set (Fin 2) := {i}

/-- Their common intersection is still an object of the diagram. -/
theorem empty : (overlap disjoint ((OrderIso.refl (Fin 2)).toOrderEmbedding)).val = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x h
  have a : x = (0 : Fin 2) := h 0
  have b : x = (1 : Fin 2) := h 1
  exact zero_ne_one (a.symm.trans b)

/-- Repeating a nonempty member is allowed. The two indices give the
same region even before passing to an isomorphism of coefficient groups. -/
theorem repeated :
    overlap (fun _ : Fin 2 => ({0} : Set ℕ)) ((OrderIso.refl (Fin 2)).toOrderEmbedding) =
      piece (fun _ : Fin 2 => ({0} : Set ℕ)) 0 := by
  apply Subtype.ext
  ext x
  exact ⟨fun h => h 0,fun h _ => h⟩

end Test

end SHIGURE.Cech
