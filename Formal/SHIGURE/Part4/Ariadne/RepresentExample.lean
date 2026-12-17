import Formal.SHIGURE.Part4.Ariadne.RepresentData
import Formal.SHIGURE.Part4.Ariadne.RecodeInputTest

/-! # Computing the public entry under the rational change of basis -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample Module Recode Represent

/-- Theorem 11.7, step 5. The finite computation on the actual public
entry agrees with the comparison. Copying the old coefficient fails
even when no internal freedom exists. -/
theorem public_algorithm :
    let C := fun _ : Bool => repeatedChart ℚ
    let a := (decode basisOne C Set.univ).symm (repeatGlue ℚ 1)
    let F := Recode.convert basisOne basisTwo C Set.univ
      (repeated_external ℚ) (repeated_cover ℚ).1.2
    let d : (C true).U.edges := ⟨loopName true, trivial⟩
    let z := (pairAt basisOne C Set.univ a true d).1
    let w := transform (basisOne vertex) (basisTwo vertex).coord z ()
    w = (pairAt basisTwo C Set.univ (F.obj a) true d).1 () ∧
      w = 1 / 2 ∧ w ≠ z () := by
  intro C a F d z w
  have h : w = (pairAt basisTwo C Set.univ (F.obj a) true d).1 () := by
    unfold F
    rw [convert_pair]
    exact transform_apply (basisOne vertex) (basisTwo vertex) z ()
  have hw := h.trans public_change.2.1
  have hz : z () = 1 := public_change.1
  exact ⟨h, hw, by rw [hw, hz, Ne, div_eq_iff (by decide : (2 : ℚ) ≠ 0), one_mul]; decide⟩

end SHIGURE.Ariadne.ReferenceExample
