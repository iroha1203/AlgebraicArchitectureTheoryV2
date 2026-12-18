import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalFactor
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalKernel

/-! # Descent to the ring sheaf quotient in Section 12.7 -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v})
  {X Y : Cᵒᵖ}
variable {O} (J : GrothendieckTopology C)
namespace Ideals
variable (A : Ideals O)

variable {D : Cᵒᵖ ⥤ CommRingCat.{max u v}} (g : O ⟶ D)

/-- A map of ambient rings killing the ideal descends to the quotient sheaf. -/
def lift (h : ∀ X (x : O.obj X), x ∈ A.atObj X → g.app X x = 0)
    (hd : Presheaf.IsSheaf J D) : A.quotient J ⟶ D :=
  sheafifyLift J (A.factor g h) hd

/-- The descended map has exactly the prescribed values. -/
theorem project_lift (h : ∀ X (x : O.obj X), x ∈ A.atObj X → g.app X x = 0)
    (hd : Presheaf.IsSheaf J D) : A.project J ≫ A.lift J g h hd = g := by
  rw [project,lift,Category.assoc,toSheafify_sheafifyLift,reduce_factor]

/-- The map into any sheaf is uniquely determined by its ambient values. -/
theorem unique (hd : Presheaf.IsSheaf J D) (a b : A.quotient J ⟶ D)
    (h : A.project J ≫ a = A.project J ≫ b) : a = b := by
  apply sheafify_hom_ext J a b hd
  ext X z
  obtain ⟨x,rfl⟩ := A.reduce_onto X z
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h X) x

end Ideals

end SHIGURE.Conormal
