import Formal.SHIGURE.Part7.LocalReconstruction.FragmentReconstruction
import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralRecoveryTest

/-! # The local limit over a category with parallel arrows (Theorem 22.2)

## Implementation notes

Keep the actual arrows from the filtered example of Chapter 13. Restriction
acts identically on declarations along both arrows. On the solution labels
the same arrows act differently, so the indexing category matters.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Stages

open CategoryTheory CategoryTheory.Limits Opposite DeclarationContext StrictMatching
open Fragments.General.Test

attribute [local instance] indexCategory

variable {P : PrimitivePresentation.{0}} (U : DeclarationContext P)

/-- Two distinct arrows of the filtered index induce the same transition
of local categories, but different maps on the possible solution labels. -/
theorem parallel_test :
    ∃ i : (cover U).Index, ∃ f g : i ⟶ i, f ≠ g ∧
      (diagram (all U)).map f.op = (diagram (all U)).map g.op ∧
      alternatives.map f.op ≠ alternatives.map g.op := by
  let i : (cover U).Index := SingleObj.star (ZMod 2)
  let f : i ⟶ i := (0 : ZMod 2)
  let g : i ⟶ i := (1 : ZMod 2)
  refine ⟨i, f, g, (zero_ne_one : (0 : ZMod 2) ≠ 1), parallel _ f g, fun h => ?_⟩
  have k := congrArg (fun t : alternatives.obj (op i) ⟶ alternatives.obj (op i) =>
    t (1 : ZMod 2)) h
  change (1 : ZMod 2) * 0 = 1 * 1 at k
  rw [mul_zero, one_mul] at k
  exact zero_ne_one k

/-- The native category is the limit on this very index. A compatible
reading of all models exists, while the label one cannot be used. -/
theorem recovery_test :
    letI : IsFiltered (cover U).Index := filtered
    Nonempty (IsLimit (cone (all U))) ∧
      (∃ x : alternatives.sections, (readings U).global x = 𝟭 (Native U)) ∧
      ∀ x : alternatives.sections, x.val (op (SingleObj.star _)) ≠ (1 : ZMod 2) := by
  letI : IsFiltered (cover U).Index := filtered
  obtain ⟨x, hx, _⟩ := Fragments.General.Test.identity U
  exact ⟨⟨limit (all U)⟩, ⟨x, hx⟩, excluded.2⟩

end SHIGURE.Reconstruction.Stages
