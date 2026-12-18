import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalGenerators
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The quotient presheaf before sheafification in (12.6) -/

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

/-- Restriction in the presheaf of sectionwise quotient rings. -/
def cut (f : X ⟶ Y) : O.obj X ⧸ A.atObj X →+* O.obj Y ⧸ A.atObj Y :=
  Ideal.Quotient.lift (A.atObj X)
    ((Ideal.Quotient.mk (A.atObj Y)).comp (O.map f).hom) fun _ h =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (A.stable f h)

/-- Restrictions of represented sections are represented by their restrictions. -/
theorem cut_mk (f : X ⟶ Y) (x : O.obj X) :
    A.cut f (Ideal.Quotient.mk (A.atObj X) x) =
      Ideal.Quotient.mk (A.atObj Y) (O.map f x) := rfl

/-- The sectionwise quotient is used only as the input to sheafification. -/
def raw : Cᵒᵖ ⥤ CommRingCat.{t} where
  obj X := CommRingCat.of (O.obj X ⧸ A.atObj X)
  map f := CommRingCat.ofHom (A.cut f)
  map_id X := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    change A.cut _ _ = Ideal.Quotient.mk (A.atObj X) x
    rw [cut_mk,O.map_id]
    rfl
  map_comp {X Y Z} f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    change A.cut (f ≫ g) _ = A.cut g (A.cut f (Ideal.Quotient.mk (A.atObj X) x))
    rw [cut_mk,cut_mk,cut_mk,O.map_comp]
    rfl

/-- The natural map to the sectionwise quotient. -/
def reduce : O ⟶ A.raw where
  app X := CommRingCat.ofHom (Ideal.Quotient.mk (A.atObj X))
  naturality _ _ _ := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun _ => rfl

/-- Each section of this presheaf has an ambient representative. -/
theorem reduce_onto (X : Cᵒᵖ) : Function.Surjective (A.reduce.app X) :=
  Ideal.Quotient.mk_surjective

end Ideals

end SHIGURE.Conormal
