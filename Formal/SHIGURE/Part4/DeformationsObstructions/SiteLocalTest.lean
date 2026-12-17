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

/-- In (12.6) two identities cannot give the required exactness,
since the section one has a preimage but does not vanish. -/
theorem not_kernel_id_id : ¬ Kernel (𝟙 integerFunctions) (𝟙 integerFunctions) := by
  intro h
  let x : Unit → ℤ := fun _ => 1
  have e := (h.exact Unit x).mpr ⟨x,rfl⟩
  exact one_ne_zero (α := ℤ) (congrFun e ())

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
