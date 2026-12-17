import Formal.SHIGURE.Part4.DeformationsObstructions.SiteAction
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteLocalTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteAdd
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteVanish

/-! # Correcting a nonconstant local choice and translating a global lift -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t


namespace Test
open Kernel

/-- Test Theorem 12.13 for the zero endomorphism. The zero section gives a lift. -/
def base : Fiber (0 : integerFunctions ⟶ integerFunctions) (0 : Unit → ℤ) :=
  ⟨0,rfl⟩

/-- The domain in Theorem 12.13 can be proper. For the same zero
map the section one has no lift even on the single cover member. -/
theorem one_not_liftable : (fun _ : Unit => (1 : ℤ)) ∉
    liftable two (0 : integerFunctions ⟶ integerFunctions) := by
  rintro ⟨x⟩
  have e := congrFun (congrFun x.property ()) true
  exact zero_ne_one (α := ℤ) e

/-- A local choice with nonzero differences and the zero global lift
give the same connecting value. -/
theorem connecting_zero :
    full.connecting pairs ⟨0,show Nonempty (Choices two (0 : integerFunctions ⟶ integerFunctions)
      0) from ⟨localMark⟩⟩ = 0 :=
  full.necessary pairs ⟨localMark⟩ base.val base.property

/-- Subtracting the original mark produces a compatible family of lifts. -/
theorem can_correct : ∃ y : Choices two (0 : integerFunctions ⟶ integerFunctions) 0,
    delta pairs integerFunctions 0 (encode pairs integerFunctions y.val) = 0 :=
  full.correct pairs localMark (sheet mark) (full.image pairs localMark).symm

/-- The coefficient with value one moves the zero lift to a different lift. -/
theorem moved : (full.torsor ⟨base⟩).vadd (fun _ => 1) base ≠ base := by
  intro h
  have e := congrArg (fun x => x.val ()) h
  exact one_ne_zero (α := ℤ) ((zero_add _).symm.trans e)

end Test

end SHIGURE.SiteCech
