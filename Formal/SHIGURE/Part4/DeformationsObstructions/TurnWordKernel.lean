import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordData

/-! # Evaluating the actual repair relations of Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable {A B : Set (V ⊕ E)}
open FreeAbelianGroup

/-- Evaluation kills the entire relation subgroup, including restrictions
and negative combinations of its generators. -/
theorem perform_relations : relations m A ≤ (perform m A).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z (h1 | ⟨⟨x,y⟩,rfl⟩)
  · rw [Set.mem_singleton_iff] at h1
    subst z
    exact AddMonoidHom.mem_ker.mpr (congrArg Additive.ofMul (perform_of (1 : atoms m A)))
  · apply AddMonoidHom.mem_ker.mpr
    change perform m A (of x + of y - of (x * y)) = 0
    rw [map_sub,map_add,sub_eq_zero]
    apply Additive.toMul.injective
    rw [toMul_add,perform_of,perform_of,perform_of]

/-- A single letter is a repair relation exactly for the identity family. -/
theorem of_relation (s : atoms m A) : of s ∈ relations m A ↔ s = 1 := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ of_identity⟩
  exact (perform_of s).symm.trans
    (congrArg Additive.toMul (AddMonoidHom.mem_ker.mp (perform_relations h)))

end Graph
end SHIGURE.Rotation
