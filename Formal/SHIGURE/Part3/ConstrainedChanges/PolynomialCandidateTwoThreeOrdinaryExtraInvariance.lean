import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeOrdinaryExtraLocus
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraInvariant

/-! # The actual ordinary extra polynomial is invariant on permitted frames -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory MvPolynomial
open SemanticChanges SemanticChanges.CompletionCandidates IndependentMarkedDiagram

/-- The extra locus depends on the specified ordinary coordinate, so an
original comparison preserving that coordinate preserves the unit test. -/
theorem ordinaryUnit_originalExtrasInvariant :
    originalOrdinaryUnitDiagram.OriginalExtrasInvariant ordinaryStatePrescription.labels := by
  intro R _ q source target preserves
  letI : Algebra ℤ R := (extraTestScalarMap (T := integral) q).toAlgebra
  let x := OriginalAffineTest.readout originalOrdinaryUnitDiagram source
  let y := OriginalAffineTest.readout originalOrdinaryUnitDiagram target
  have coordinate : x.coordinates ordinaryStateCoordinate = y.coordinates ordinaryStateCoordinate :=
    preserves ordinaryStateCoordinate (Set.mem_singleton _)
  have value : aeval x.coordinates (ordinaryUnitSpec.unitValue ()) =
      aeval y.coordinates (ordinaryUnitSpec.unitValue ()) := by
    change aeval x.coordinates (C (4 : ℤ) - X ordinaryStateCoordinate) =
      aeval y.coordinates (C (4 : ℤ) - X ordinaryStateCoordinate)
    calc
      _ = aeval x.coordinates (C (4 : ℤ)) - aeval x.coordinates (X ordinaryStateCoordinate) := map_sub _ _ _
      _ = aeval y.coordinates (C (4 : ℤ)) - aeval y.coordinates (X ordinaryStateCoordinate) := by
        apply congrArg₂ (fun a b : R => a - b)
        · exact (MvPolynomial.aeval_C x.coordinates (4 : ℤ)).trans
            (MvPolynomial.aeval_C y.coordinates (4 : ℤ)).symm
        · exact (MvPolynomial.aeval_X (R := ℤ) x.coordinates ordinaryStateCoordinate).trans
            (coordinate.trans (MvPolynomial.aeval_X (R := ℤ) y.coordinates ordinaryStateCoordinate).symm)
      _ = _ := (map_sub _ _ _).symm
  change x.OriginalExtraConditions ↔ y.OriginalExtraConditions
  constructor
  · intro h
    constructor
    · intro i
      nomatch i
    · intro i
      cases i
      exact (congrArg (fun a : R => IsUnit a) value).mp (h.unit ())
  · intro h
    constructor
    · intro i
      nomatch i
    · intro i
      cases i
      exact (congrArg (fun a : R => IsUnit a) value).mpr (h.unit ())

/-- The actual prescription supplies invariance on the locus used by Theorem 8.6. -/
theorem ordinaryUnit_allowed_invariant :
    originalOrdinaryUnitDiagram.OriginalAllowedExtrasInvariant ordinaryStatePrescription :=
  OriginalExtrasInvariant.allowed ordinaryUnit_originalExtrasInvariant

/-- Without a prescribed coordinate, both frames qualify. Their extra
conditions disagree, even though their original diagram is identical. -/
theorem ordinaryUnit_not_allowed_invariant :
    ¬ originalOrdinaryUnitDiagram.OriginalAllowedExtrasInvariant
      ⟨∅, fun _ => 1⟩ := by
  intro inv
  have h := inv OrdinaryThreeRing ordinaryThreeMap
    (originalOrdinaryUnitTest false) (originalOrdinaryUnitTest true)
    (fun i hi => (Set.notMem_empty i hi).elim) (fun i hi => (Set.notMem_empty i hi).elim)
  exact ordinaryUnit_other_frame_rejected (h.mp ordinaryUnit_allowed_positive.2)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
