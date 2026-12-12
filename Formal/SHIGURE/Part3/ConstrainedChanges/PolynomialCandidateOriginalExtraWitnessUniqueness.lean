import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraEvaluation

/-! # The stored inverse of each original scalar unit is uniquely determined -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData

open MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {P : PolynomialDiagramSpec k} {x : P.RawData R}

/-- A witness verifies the original extra conditions on the same coordinate record. -/
theorem OriginalExtraWitness.conditions (h : x.OriginalExtraWitness) : x.OriginalExtraConditions :=
  ⟨h.equation, fun i => isUnit_iff_exists_inv'.mpr ⟨h.inverse i, h.inverse_mul i⟩⟩

/-- Two records of inverse variables over the same original coordinates agree. -/
theorem OriginalExtraWitness.unique (a b : x.OriginalExtraWitness) : a = b := by
  have inverse : a.inverse = b.inverse := by
    funext i
    exact (a.conditions.unit i).mul_right_cancel ((a.inverse_mul i).trans (b.inverse_mul i).symm)
  cases a
  cases b
  cases inverse
  rfl

end SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData
