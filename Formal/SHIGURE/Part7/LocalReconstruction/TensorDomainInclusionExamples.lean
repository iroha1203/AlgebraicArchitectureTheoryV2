import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusion
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainChangeExamples

/-! # Distinguishing the inclusion Laws of Setting 10.1 over the integers

## Implementation notes

The two nullary declarations have the same input module. Keeping the
ordinary structure and even the split condition fixed makes the inclusion
test independent of the equations of Theorem 22.2a(1). Swapping the two
declarations checks the direction of the implication.
-/

noncomputable section

namespace SHIGURE.Reconstruction.TensorDomains.IntegerTests

open Inclusions Extension

/-- The nullary relation entails that the partial constant is defined. -/
def inclusion : DomainLaws.Clause signature :=
  ⟨[], ⟨.inl (), rfl⟩, ⟨.inr (), rfl⟩⟩

/-- The converse clause on the very same signature. -/
def converse : DomainLaws.Clause signature :=
  ⟨[], ⟨.inr (), rfl⟩, ⟨.inl (), rfl⟩⟩

/-- The zero domain also splits, so this test is independent of flatness. -/
theorem bottom_split : (DomainTables.read (⊥ : Submodule ℤ Input)).Split := by
  refine ⟨0, ?_⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (show x.val = 0 from x.property).symm

/-- Ordinary entries and permission for every scalar change coincide. -/
theorem same_ordinary :
    (table ⊤ ⊤).ordinary = (table ⊤ ⊥).ordinary ∧
    Split (table ⊤ ⊤).assemble ∧ Split (table ⊤ ⊥).assemble :=
  ⟨rfl, split_tests.1, fun _ => top_split, fun _ => bottom_split⟩

/-- On affine models the empty tensor witnesses failure of just one direction. -/
theorem inclusion_models :
    Holds (table ⊤ ⊤).assemble inclusion ∧
    ¬ Holds (table ⊤ ⊥).assemble inclusion ∧ Holds (table ⊤ ⊥).assemble converse := by
  refine ⟨show (⊤ : Submodule ℤ Input) ≤ ⊤ from le_rfl, fun h => ?_,
    show (⊥ : Submodule ℤ Input) ≤ ⊤ from bot_le⟩
  have m : point ∈ (⊥ : Submodule ℤ Input) :=
    h (show point ∈ (⊤ : Submodule ℤ Input) from Submodule.mem_top)
  exact point_ne_zero m

/-- Local answers detect the same distinction even though the split test cannot. -/
theorem inclusion_tests :
    Tests (table ⊤ ⊤) inclusion ∧ ¬ Tests (table ⊤ ⊥) inclusion ∧
      Tests (table ⊤ ⊥) converse :=
  ⟨(tests_iff _ _).mpr inclusion_models.1,
    fun h => inclusion_models.2.1 ((tests_iff _ _).mp h),
    (tests_iff _ _).mpr inclusion_models.2.2⟩

end SHIGURE.Reconstruction.TensorDomains.IntegerTests
