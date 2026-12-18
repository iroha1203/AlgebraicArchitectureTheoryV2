import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralParallelTest

/-! # Recovery with two solutions and two parallel transitions -/

noncomputable section
namespace SHIGURE.Fragments.General
universe u v w t r z
open CategoryTheory Opposite DeclarationContext StrictMatching
namespace Test
variable {P : PrimitivePresentation.{0}} (U : DeclarationContext P)

/-- One piece with all declarations and parallel index arrows. -/
def cover : DeclarationCover U where
  Index := Index
  piece _ := U
  subset _ := le_rfl
  covers a := ⟨SingleObj.star _,a⟩

/-- Use the actual endomorphism monoid on the unique index. -/
def indexCategory : Category.{0} (cover U).Index :=
  inferInstanceAs (Category Index)

attribute [local instance] indexCategory

/-- Both index arrows induce the same inclusion. -/
theorem all : Inclusions (cover U) where
  along _ := le_rfl

/-- Each possible solution has the canonical interpretation. -/
def readings : Reading (all U) alternatives (Cat.of (Native U)) where
  read i _ := Selected.modelRestriction ((cover U).subset i)
  cut {_ j} a _ := Selected.modelRestriction_comp ((cover U).subset j) ((all U).along a)

/-- The surviving solution recovers all native maps. A label of one
was excluded by the parallel transitions, despite identical reducts. -/
theorem identity :
    letI : IsFiltered (cover U).Index := filtered
    ∃ x : alternatives.sections, (readings U).global x = 𝟭 (Native U) ∧
      x.val (op (SingleObj.star _)) ≠ (1 : ZMod 2) := by
  letI : IsFiltered (cover U).Index := filtered
  obtain ⟨x⟩ := excluded.1
  exact ⟨x,((readings U).only x (𝟭 (Native U)) (fun _ => rfl)).symm,excluded.2 x⟩

end Test

end SHIGURE.Fragments.General
