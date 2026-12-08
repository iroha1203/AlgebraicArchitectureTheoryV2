import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraEvaluation

/-! # The same original unit evaluation forces the same pulled inverse -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData

open MvPolynomial

variable {k R S C : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing C]
    [Algebra k R] [Algebra k S] {P : PolynomialDiagramSpec k} {x : P.RawData R} {y : P.RawData S}

/-- Two actual unit evaluations with the same scalar on a comparison test
have the same pulled inverse. The full coordinate records are independent. -/
theorem OriginalExtraWitness.mapped_inverse_eq_of_same_unit
    (source : x.OriginalExtraWitness) (target : y.OriginalExtraWitness) (i : P.UnitName)
    (f : R →+* C) (g : S →+* C)
    (same : f (aeval x.coordinates (P.unitValue i)) = g (aeval y.coordinates (P.unitValue i))) :
    f (source.inverse i) = g (target.inverse i) := by
  have src : f (source.inverse i) * f (aeval x.coordinates (P.unitValue i)) = 1 := by
    rw [← map_mul, source.inverse_mul, map_one]
  have dst : g (target.inverse i) * g (aeval y.coordinates (P.unitValue i)) = 1 := by
    rw [← map_mul, target.inverse_mul, map_one]
  have unit : IsUnit (g (aeval y.coordinates (P.unitValue i))) :=
    isUnit_iff_exists_inv'.mpr ⟨g (target.inverse i), dst⟩
  rw [same] at src
  exact unit.mul_right_cancel (src.trans dst.symm)

end SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData
