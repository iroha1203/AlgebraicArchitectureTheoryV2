import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraEvaluation

/-!
# Inverse records for the fixed coordinates of Definition 8.5

These API lemmas justify reconstruction and the comparison cocycle in
Theorem 8.6. The two records have the same original readout, hence the
same unit polynomials evaluated at the same coordinates. No agreement of
evaluations across different frames is required.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData

open MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {P : PolynomialDiagramSpec k} {x : P.RawData R}

/-- Recover the semantic unit condition of Definition 8.5 from the
candidate equation tⱼ gⱼ = 1 over the given commutative ring. -/
theorem OriginalExtraWitness.conditions (h : x.OriginalExtraWitness) : x.OriginalExtraConditions :=
  ⟨h.equation, fun i => isUnit_iff_exists_inv'.mpr ⟨h.inverse i, h.inverse_mul i⟩⟩

/-- Cancel the common unit in the inverse equations. This identifies
the reconstructed record with the given local record in Theorem 8.6. -/
theorem OriginalExtraWitness.unique (a b : x.OriginalExtraWitness) : a = b := by
  have inverse : a.inverse = b.inverse := by
    funext i
    exact (a.conditions.unit i).mul_right_cancel ((a.inverse_mul i).trans (b.inverse_mul i).symm)
  cases a
  cases b
  cases inverse
  rfl

end SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData
