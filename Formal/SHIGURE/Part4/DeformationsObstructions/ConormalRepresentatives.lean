import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalProjection

/-! # Representatives of sections of the kernel in (12.6) -/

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

variable (h : A.Local J)

/-- Over any domain where a kernel section is represented, the representative
already lies in the ideal, without changing the domain. -/
theorem representative {z : ((A.square J).quotient J).obj X}
    (hz : (A.projection J h).app X z = 0) {x : O.obj X}
    (hx : ((A.square J).project J).app X x = z) : x ∈ A.atObj X := by
  rw [← project_zero J A h,← triangle_apply J A h,hx,hz]

/-- Any restriction of a kernel section remains in the kernel. -/
theorem restrict_zero {z : ((A.square J).quotient J).obj X}
    (hz : (A.projection J h).app X z = 0) (f : X ⟶ Y) :
    (A.projection J h).app Y (((A.square J).quotient J).map f z) = 0 := by
  rw [NatTrans.naturality_apply,hz,map_zero]

/-- Locally every kernel section comes from the prescribed ideal. -/
theorem local_representatives (z : ((A.square J).quotient J).obj X)
    (hz : (A.projection J h).app X z = 0) :
    ∃ S ∈ J X.unop, ∀ {V : C} (f : V ⟶ X.unop), S f →
      ∃ a ∈ A.atObj (op V), ((A.square J).project J).app (op V) a =
        ((A.square J).quotient J).map f.op z := by
  haveI := (A.square J).locally_onto J
  refine ⟨_,Presheaf.imageSieve_mem J ((A.square J).project J) z,?_⟩
  rintro V f ⟨a,ha⟩
  exact ⟨a,A.representative J h (A.restrict_zero J h hz f.op) ha,ha⟩

end Ideals

end SHIGURE.Conormal
