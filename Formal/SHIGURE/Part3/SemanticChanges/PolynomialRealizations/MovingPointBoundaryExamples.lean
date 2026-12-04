import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingKernelModelExamples

/-! # Zero rings, zero ranks and a nonflat coefficient map in the full point correspondence

The same quotient classification recovers the original actual models in the
degenerate cases. Integer reduction modulo two compares direct restriction
of the independent models with postcomposition of the quotient point.
-/
noncomputable section
namespace SHIGURE.PolynomialRealizations.MovingPointBoundaryExamples
open ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples
  MovingIdealBoundaryExamples MovingPointBasicExamples MovingKernelModelExamples

/-- The actual zero-ring ambient solution descends by the same quotient universal property. -/
def zeroRingQuotientPoint :
    MovingCoordinateRing validEquations validEquations quadraticBounds quadraticBounds fixedData
      →ₐ[ℤ] ZMod 1 :=
  (movingQuotientPointEquiv validEquations validEquations quadraticBounds quadraticBounds
    fixedData (ZMod 1)).symm ⟨zeroRingPoint, zeroRingPoint_kills_ideal⟩

/-- The complete source model is the original scalar-reduced model, even over the zero ring. -/
theorem zeroRingQuotientPoint_source :
    (movingPointEquiv validEquations validEquations quadraticBounds quadraticBounds fixedData
      zeroRingQuotientPoint).source = model.baseChange (algebraMap ℤ (ZMod 1)) := by
  change (movingAmbientSemanticEquiv validEquations validEquations quadraticBounds quadraticBounds
    fixedData (movingQuotientPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      fixedData (ZMod 1) zeroRingQuotientPoint)).source = _
  dsimp only [zeroRingQuotientPoint]
  rw [Equiv.apply_symm_apply]
  exact zeroRingSource_eq

/-- Rank-zero models also yield quotient points without a positive-rank assumption. -/
def rankZeroQuotientPoint :
    MovingCoordinateRing validEquations validEquations quadraticBounds quadraticBounds
      MovingPrimitiveDegenerateExamples.rankZeroData →ₐ[ℤ] ℤ :=
  (movingQuotientPointEquiv validEquations validEquations quadraticBounds quadraticBounds
    MovingPrimitiveDegenerateExamples.rankZeroData ℤ).symm
      ⟨MovingPrimitiveDegenerateExamples.rankZeroPoint, rankZeroPoint_kills_ideal⟩

/-- The whole independently given zero-rank actual model is recovered. -/
theorem rankZeroQuotientPoint_source :
    (movingPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      MovingPrimitiveDegenerateExamples.rankZeroData rankZeroQuotientPoint).source =
        FixedReductDegenerateExamples.rankZeroModel ℤ := by
  change (movingAmbientSemanticEquiv validEquations validEquations quadraticBounds quadraticBounds
    MovingPrimitiveDegenerateExamples.rankZeroData
    (movingQuotientPointEquiv validEquations validEquations quadraticBounds quadraticBounds
      MovingPrimitiveDegenerateExamples.rankZeroData ℤ rankZeroQuotientPoint)).source = _
  dsimp only [rankZeroQuotientPoint]
  rw [Equiv.apply_symm_apply]
  exact rankZeroSource_eq

/-- Reduction modulo two transports the independent point exactly as it composes quotient maps. -/
theorem modTwo_naturality :
    movingPointEquiv validEquations validEquations quadraticBounds quadraticBounds fixedData
      ((Algebra.ofId ℤ (ZMod 2)).comp identityQuotientPoint) =
        identityTestPoint.mapTestAlgebra validEquations validEquations
          quadraticBounds quadraticBounds fixedData (Algebra.ofId ℤ (ZMod 2)) := by
  rw [movingPointEquiv_natural, identityQuotientPoint_recovers]

end SHIGURE.PolynomialRealizations.MovingPointBoundaryExamples
