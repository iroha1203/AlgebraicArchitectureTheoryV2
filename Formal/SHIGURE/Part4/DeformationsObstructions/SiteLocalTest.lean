import Formal.SHIGURE.Part4.DeformationsObstructions.SiteLocal
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteComplexTest

/-! # A nonzero representative of a zero specified class in Theorem 12.13 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t


namespace Test
open Kernel

/-- The sectionwise kernel of the zero endomorphism of the function presheaf. -/
theorem full : Kernel (𝟙 integerFunctions) (0 : integerFunctions ⟶ integerFunctions) where
  mono _ := Function.injective_id
  exact _ x := ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩

/-- The pair of distinct local values lies over the zero section. -/
def localMark : Choices two (0 : integerFunctions ⟶ integerFunctions) 0 :=
  ⟨fun _ => mark,by rw [map_zero]; rfl⟩

/-- Its differences survive in the coefficient cochains. -/
theorem gap_ne : full.gap pairs localMark ≠ 0 := by
  intro h
  apply mark_not_closed
  change delta pairs integerFunctions 0 (encode pairs integerFunctions localMark.val) = 0
  rw [← full.image,h,map_zero]

/-- These same differences represent zero in cohomology. -/
theorem gap_zero : classOf pairs integerFunctions 1 (full.cocycle pairs localMark) = 0 := by
  apply (classOf_zero pairs integerFunctions (n := 0) _).mpr
  exact ⟨sheet mark,(full.image pairs localMark).symm⟩

end Test

end SHIGURE.SiteCech
