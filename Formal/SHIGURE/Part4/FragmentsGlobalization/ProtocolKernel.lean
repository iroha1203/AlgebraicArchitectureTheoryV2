import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolSheaf
import Mathlib.Algebra.Category.Grp.Limits

/-! # The abelian group sheaf in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory Opposite Alternating
namespace Sections
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{t})

/-- Keep the group structure on the actual homogeneous solutions. -/
def groups : Cᵒᵖ ⥤ Ab.{t} where
  obj X := AddCommGrpCat.of (Alternating.Group (O.obj X))
  map f := AddCommGrpCat.ofHom (linear (O.map f).hom)
  map_id X := by
    ext g n
    change O.map (𝟙 X) (g.val n) = _
    rw [O.map_id]
    rfl
  map_comp f g := by
    ext c n
    change O.map (f ≫ g) (c.val n) = _
    rw [O.map_comp]
    rfl

/-- The underlying sequences form the zero fiber of the sheaf calculation. -/
theorem kernel_sheaf {F : Cᵒᵖ ⥤ CommRingCat.{max u v}} (J : GrothendieckTopology C)
    (h : Presheaf.IsSheaf J F) : Presheaf.IsSheaf J (groups F) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget Ab)).mpr
  exact isSheaf (zero F) J h

/-- Sections of the alternating fiber are actual solutions of the protocol. -/
def asLifts (X : Cᵒᵖ) : Fiber (prescribed O) X ≃ Lifts (O.obj X) :=
  Equiv.subtypeEquivRight fun c => (solution c).symm

/-- This equivalence commutes with all restrictions. -/
theorem asLifts_cut {X Y : Cᵒᵖ} (f : X ⟶ Y) (c : Fiber (prescribed O) X) :
    asLifts O Y (cut _ f c) = restrict (O.map f).hom (asLifts O X c) := rfl

end Sections

end SHIGURE.Protocol
