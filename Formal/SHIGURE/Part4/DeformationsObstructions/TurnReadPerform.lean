import Formal.SHIGURE.Part4.DeformationsObstructions.TurnReadData

/-! # Agreement of the two evaluations on every word -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable [NeZero m] (U : I → Set (V ⊕ E)) (X : (Region U)ᵒᵖ)
open FreeAbelianGroup

/-- Evaluate the generated equation class at a vertex. -/
def observe (v : Point X.unop.val) : (equations m U).Ring X →+ ZMod m :=
  ((residues m U X).trans (scalarAt v)).toRingHom.toAddMonoidHom

/-- At every vertex the comparison on a word is actual composition
evaluated at zero, including words with negative occurrences. -/
theorem extend_apply (w : FreeAbelianGroup (atoms m X.unop.val)) (v : Point X.unop.val) :
    observe U X v ((reading m U).extend X w) =
      atZero ((perform m X.unop.val w).toMul.val v) := by
  induction w using FreeAbelianGroup.induction_on with
  | C0 => rw [map_zero,map_zero,map_zero,toMul_zero]; exact atZero_one.symm
  | C1 s => rw [Saga.Reading.extend_of,perform_of]; exact chi_apply U X s v
  | Cn x ih =>
    rw [map_neg,map_neg,map_neg,toMul_neg,ih]
    exact (atZero_inv _).symm
  | Cp x y hx hy =>
    rw [map_add,map_add,map_add,toMul_add,hx,hy]
    exact (atZero_mul _ _).symm

end Graph
end SHIGURE.Rotation
