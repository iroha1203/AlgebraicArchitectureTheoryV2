import Formal.SHIGURE.Part4.Ariadne.RecodeScalar
import Formal.SHIGURE.Part4.Ariadne.RecodeInputLabels
import Formal.SHIGURE.Part4.Ariadne.UnifyExample

/-! # A nonidentity comparison on public coefficients with zero private kernel -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample Module Recode

/-- The actual comparison functor changes 1 to 1/2. The two arrays
still decode to the very same family of local points. -/
theorem public_change :
    let C := fun _ : Bool => repeatedChart ℚ
    let a := (decode basisOne C Set.univ).symm (repeatGlue ℚ 1)
    let F := Recode.convert basisOne basisTwo C Set.univ
      (repeated_external ℚ) (repeated_cover ℚ).1.2
    let d : (C true).U.edges := ⟨loopName true, trivial⟩
    (pairAt basisOne C Set.univ a true d).1 () = 1 ∧
      (pairAt basisTwo C Set.univ (F.obj a) true d).1 () = 1 / 2 ∧
      decode basisTwo C Set.univ (F.obj a) = repeatGlue ℚ 1 := by
  intro C a F d
  have e : decode basisTwo C Set.univ (F.obj a) = repeatGlue ℚ 1 :=
    (CategoryTheory.Functor.congr_obj
      (convert_decoded basisOne basisTwo C Set.univ
        (repeated_external ℚ) (repeated_cover ℚ).1.2) a).trans
      ((decode basisOne C Set.univ).apply_symm_apply (repeatGlue ℚ 1))
  refine ⟨repeat_entry_one, ?_, e⟩
  unfold pairAt
  rw [← decoded basisTwo C Set.univ, e]
  exact repeat_entry_two

end SHIGURE.Ariadne.ReferenceExample
