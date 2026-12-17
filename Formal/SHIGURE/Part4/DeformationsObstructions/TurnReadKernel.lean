import Formal.SHIGURE.Part4.DeformationsObstructions.TurnReadPerform

/-! # First completeness test for the original cyclic generators -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable [NeZero m] (U : I → Set (V ⊕ E)) (X : (Region U)ᵒᵖ)
open FreeAbelianGroup

/-- The comparison vanishes precisely on the generated relations.
A word whose reading vanishes acts by the identity permutation at
every vertex, so its one-letter normal form is trivial. -/
theorem exact_reading (w : FreeAbelianGroup (atoms m X.unop.val)) :
    (reading m U).extend X w = 0 ↔ w ∈ relations m X.unop.val := by
  rw [relation_iff]
  constructor
  · intro h
    apply Subtype.ext
    funext v
    apply atZero_injective
    rw [← extend_apply U X w v,h,map_zero]
    exact atZero_one.symm
  · intro h
    apply (residues m U X).injective
    rw [map_zero]
    apply Subtype.ext
    funext v
    exact (extend_apply U X w v).trans (by rw [h]; exact atZero_one)

/-- The kernel condition of hypothesis five, strengthened to equality. -/
theorem complete :
    ((reading m U).extend X).ker = (presentation m U).rel X :=
  SetLike.ext fun w => AddMonoidHom.mem_ker.trans (exact_reading U X w)

end Graph
end SHIGURE.Rotation
