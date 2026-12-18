import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalCompare
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalRepresentatives

/-! # Local representatives and equality of conormal classes -/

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

/-- By local generation in (12.6) a kernel section lies locally in the image
of the sectionwise quotient. -/
theorem compare_onto : Presheaf.IsLocallySurjective J (A.compare J h) where
  imageSieve_mem {U} z := by
    obtain ⟨S,hS,a⟩ := A.local_representatives J h z.val z.property
    apply J.superset_covering _ hS
    intro V f hf
    obtain ⟨x,hx,ex⟩ := a f hf
    exact ⟨A.modSquare J _ ⟨x,hx⟩,Subtype.ext ex⟩

/-- Equality of representatives is already detected before sheafification,
because the square is itself an ideal sheaf. -/
theorem compare_injective (hs : (A.square J).Local J) (X : Cᵒᵖ) :
    Function.Injective ((A.compare J h).app X) := by
  intro x y e
  obtain ⟨a,rfl⟩ := A.modSquare_onto J X x
  obtain ⟨b,rfl⟩ := A.modSquare_onto J X y
  change A.modSquare J X a = A.modSquare J X b
  rw [← sub_eq_zero,← map_sub,A.modSquare_zero]
  exact ((A.square J).project_eq J hs a.val b.val).mp (congrArg Subtype.val e)

end Ideals

end SHIGURE.Conormal
