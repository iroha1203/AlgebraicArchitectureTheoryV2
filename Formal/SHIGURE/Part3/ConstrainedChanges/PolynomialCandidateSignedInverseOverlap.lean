import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSignedInverse
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # A varying inverse on the actual D(2), D(3) overlap

## Implementation notes

Restrict the two complete signed candidates along the existing localization
maps. The rational point of D(6) detects the distinction between the two
signs. The computation over arbitrary algebras also applies in characteristic
two, where this distinction can disappear.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateChangingUnitExample

open MvPolynomial SemanticChanges.CompletionCandidates
open PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open RealizationFamilies.Marked.Examples

local notation "f₆" => Algebra.ofId ℤ OverlapRing

/-- Use the structural ℤ-algebras of the localizations in both
candidate restrictions. Uniqueness of ring maps from ℤ supplies
the compatibility of the original ring map with these structures. -/
private def overlapLeg {R : Type} [CommRing R] [Algebra ℤ R]
    (g : R →+* OverlapRing) : R →ₐ[ℤ] OverlapRing where
  toRingHom := g
  commutes' z := DFunLike.congr_fun
    (RingHom.ext_int (g.comp (algebraMap ℤ R)) (algebraMap ℤ OverlapRing)) z

/-- Theorem 8.6, restrict a whole local candidate to D(6) in its own
frame, including the stored inverse. -/
private theorem restrict_to_overlap {R : Type} [CommRing R] [Algebra ℤ R]
    (c : CandidateDiagram signedSpec ℤ) (g : R →ₐ[ℤ] OverlapRing) :
    (c.mapCoefficients (Algebra.ofId ℤ R)).mapCoefficients g = c.mapCoefficients f₆ := by
  rw [CandidateDiagram.mapCoefficients_comp, Algebra.comp_ofId]

/-- Theorem 8.6. The nonidentity comparison on D(6) recovers the actual
D(3) inverse from D(2). Copying the source inverse fails the target
equation, even though both records satisfy all the original conditions. -/
theorem signedInverse_overlap :
    let c := (positive.toCandidate.mapCoefficients
      (Algebra.ofId ℤ (Localization.Away (2 : ℤ)))).mapCoefficients
        (overlapLeg twoThreeOverlapTwoRingHom)
    let d := (negative.toCandidate.mapCoefficients
      (Algebra.ofId ℤ (Localization.Away (3 : ℤ)))).mapCoefficients
        (overlapLeg twoThreeOverlapThreeRingHom)
    let G := (signOver f₆).matrices
    G ≠ 1 ∧ c.data.changeChart G = d.data ∧
      aeval c.data.coordinates (signedSpec.unitValue ()) ≠
        aeval d.data.coordinates (signedSpec.unitValue ()) ∧
      (signedTransfer G (signedRecord c)).inverse () = d.unitInverse () ∧
      c.unitInverse () ≠ d.unitInverse () ∧
      c.unitInverse () * aeval d.data.coordinates (signedSpec.unitValue ()) ≠ 1 := by
  dsimp only
  rw [restrict_to_overlap, restrict_to_overlap]
  let c := positive.toCandidate.mapCoefficients f₆
  let d := negative.toCandidate.mapCoefficients f₆
  let G := (signOver f₆).matrices
  have chart : c.data.changeChart G = d.data := (signOver f₆).changeChart_eq
  have distinct : (1 : OverlapRing) ≠ -1 := by
    intro h
    have e := congrArg overlapToRational h
    norm_num at e
  have h := signedInverse_cocycle f₆
  have src : aeval c.data.coordinates (signedSpec.unitValue ()) = 1 := h.1
  have dst : aeval d.data.coordinates (signedSpec.unitValue ()) = -1 := by
    rw [← chart]
    exact h.2.2.1
  have val : aeval c.data.coordinates (signedSpec.unitValue ()) ≠
      aeval d.data.coordinates (signedSpec.unitValue ()) := by
    rw [src, dst]
    exact distinct
  have first : c.unitInverse () = 1 := h.2.1
  have second : d.unitInverse () = -1 := by
    change f₆ (negative.toCandidate.unitInverse ()) = -1
    rw [unitInverse_changes.2.1, map_neg, map_one]
  refine ⟨?_, chart, val, ?_, ?_, ?_⟩
  · intro eq
    have same : G = 1 := eq
    rw [same, PolynomialDiagramSpec.RawData.changeChart_one] at chart
    exact val (congrArg (fun x : signedSpec.RawData OverlapRing =>
      aeval x.coordinates (signedSpec.unitValue ())) chart)
  · exact h.2.2.2.1.trans second.symm
  · exact fun eq => distinct (first.symm.trans (eq.trans second))
  · change c.unitInverse () * aeval d.data.coordinates (signedSpec.unitValue ()) ≠ 1
    rw [first, dst, one_mul]
    exact Ne.symm distinct

end SHIGURE.ConstrainedChanges.PolynomialCandidateChangingUnitExample
