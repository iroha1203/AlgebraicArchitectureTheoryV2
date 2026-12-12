import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseInputs
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignLocus

/-! # Local grammar on the D(2) and D(3) cover

## Implementation notes

Keep the nonlinear chart and both fixed identifications on
each open. Test the distinction between a well-typed scalar
and a valid inverse entry.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory IndependentMarkedDiagram

local notation "positive" => twoSignDeclaration false

/-- Theorem 8.6. The actual two-chart presentation with the
two named identifications is recovered in full. -/
theorem twoSign_words :
    assembleWords positive (checkedQuote positive twoSignRecorded) = twoSignRecorded :=
  assembleWords_quote positive twoSignRecorded

/-- Theorem 8.6. Replacing the inverse entries with the scalar
zero yields bounded expressions rejected at the D(3) test. -/
theorem twoSign_words_rejected :
    ¬ AssemblyChecks positive (wordEntries
      (withInverseInputs twoSignRecorded.1 (fun _ _ => 0))) := by
  let f : OrdinaryThreeRing →+* ℚ :=
    IsLocalization.Away.lift (g := Int.castRingHom ℚ) (x := 3)
      (by change IsUnit (3 : ℚ); norm_num)
  letI : Nontrivial (twoSignRecorded.1.U.X (1 : Fin 2)) :=
    show Nontrivial OrdinaryThreeRing from
      ⟨0, 1, fun h => (zero_ne_one : (0 : ℚ) ≠ 1)
        ((map_zero f).symm.trans ((congrArg f h).trans (map_one f)))⟩
  exact zeroInverse_rejected positive twoSignRecorded.1 (fun _ _ => 0) (1 : Fin 2) () rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
