import Formal.SHIGURE.Part4.DeformationsObstructions.TurnAtomRelations
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaWordQuotient

/-! # Restriction of the actual product relations in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable {A B : Set (V ⊕ E)}
open FreeAbelianGroup

/-- Each relation restricts to a relation because the componentwise
forgetful map preserves the identity and the actual composition. -/
theorem relations_cut (h : A ⊆ B) :
    relations m B ≤ (relations m A).comap (FreeAbelianGroup.map (cutAtom h)) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z (h1 | ⟨⟨x,y⟩,rfl⟩)
  · rw [Set.mem_singleton_iff] at h1
    subst z
    change FreeAbelianGroup.map (cutAtom h) (of (1 : atoms m B)) ∈ relations m A
    rw [map_of_apply,map_one]
    exact of_identity
  · change FreeAbelianGroup.map (cutAtom h) (of x + of y - of (x * y)) ∈ relations m A
    rw [map_sub,map_add,map_of_apply,map_of_apply,map_of_apply,map_mul]
    exact of_product _ _

/-- The semantic input to Theorem 12.6 uses only the permutation groups
and the membership of vertices in regions. -/
def presentation (m : ℕ) (U : I → Set (V ⊕ E)) : Saga.Presentation (Region U) where
  S := supported m U
  rel X := relations m X.unop.val
  stable f := relations_cut (leOfHom f.unop)

end Graph
end SHIGURE.Rotation
