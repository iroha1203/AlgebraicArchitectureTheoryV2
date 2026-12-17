import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalGenerated

/-! # Local generation for the trivial topology -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{t})
  {X Y : Cᵒᵖ}
variable {O} (J : GrothendieckTopology C)
namespace Ideals
variable (A : Ideals O)

/-- For the trivial topology in Section 12.7, locality is already tested by the identity. -/
theorem close_bot (X : Cᵒᵖ) :
    (A.close ⊥).atObj X = A.atObj X := by
  apply le_antisymm _ (A.le_close _ _)
  intro x hx
  have h := GrothendieckTopology.bot_covering.mp ((A.close_iff _ x).mp hx)
  have e : A.locus x (𝟙 X.unop) := by rw [h]; trivial
  rw [locus_iff,op_id,O.map_id] at e
  exact e

end Ideals

end SHIGURE.Conormal
