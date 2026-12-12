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

/-- The rational point of D(3) distinguishes zero and one in both tests. -/
private theorem three_zero_ne_one : (0 : OrdinaryThreeRing) ≠ 1 := by
  intro h
  let f : OrdinaryThreeRing →+* ℚ :=
    IsLocalization.Away.lift (g := Int.castRingHom ℚ) (x := 3)
      (by change IsUnit (3 : ℚ); norm_num)
  exact (zero_ne_one : (0 : ℚ) ≠ 1) ((map_zero f).symm.trans ((congrArg f h).trans (map_one f)))

/-- Definition 8.5. The pair (1, 0) of rank-one scalar
expressions does not pass the two-product test on D(3). -/
theorem twoSign_badInversePair :
    ¬ ∃ w : InverseWords twoSignSpec OrdinaryThreeRing 1,
      w.val = (matrixQuote twoSignSpec 1, matrixQuote twoSignSpec 0) := by
  rintro ⟨w, e⟩
  have eq := w.property.1
  rw [e] at eq
  simp only [matrixQuote_value, mul_zero] at eq
  have h : (0 : OrdinaryThreeRing) = 1 := by
    simpa using congrArg (fun M : Matrix (Fin 1) (Fin 1) OrdinaryThreeRing => M 0 0) eq
  exact three_zero_ne_one h

/-- Theorem 8.6. Even before assembly the zero input fails
to read the actual inverse record on D(3). -/
theorem twoSign_zero_not_reads :
    let C := twoSignRecorded.1
    let r : C.U.I₀ := (1 : Fin 2)
    letI : Algebra ℤ (C.U.X r) := (extraTestScalarMap (T := integral) (C.U.f r)).toAlgebra
    ¬ ReadsChart C positive r (twoSignRecorded.2 r)
      (chartQuote twoSignSpec (C.D.core r) (fun _ => 0),
        fixedQuote twoSignSpec C.D r (C.arrays r)) := by
  intro C r
  letI : Algebra ℤ (C.U.X r) := (extraTestScalarMap (T := integral) (C.U.f r)).toAlgebra
  intro h
  have z := (congrFun h.2.2.1.symm ()).trans (congrFun
    (chartQuote_inverse twoSignSpec (C.D.core r) (fun _ => 0)) ())
  have eq := (twoSignRecorded.2 r).val.inverse_mul ()
  rw [z, zero_mul] at eq
  exact three_zero_ne_one eq

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
