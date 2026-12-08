import Formal.SHIGURE.Part3.SemanticChanges.NativeRetainedTensorMergedNestedNonflat
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContextEdges
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContextComposite

/-! # The original proper nonflat retained change as a raw two-edge path -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample.Indexed

open CategoryTheory TensorRealization FixedRetained

private abbrev polynomials : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (Polynomial ℚ)
private noncomputable abbrev polynomialDatum := (fixedDataChange polynomialCoefficients).obj valueData

private noncomputable abbrev polynomialPathEvaluation :=
  retainedRawPathsEquivalence identifications names (@kept) upper (@trees upper)
    polynomials polynomialDatum 2

/-- The actual original merged-sort change followed by its target identity. -/
noncomputable def originalRetainedMixedChain :
    ChangeNerveGroupoid (Total identifications upper names (@kept) (@trees upper)
      polynomials polynomialDatum) 2 :=
  ⟨ComposableArrows.mk₂ originalPolynomialTotalH (𝟙 _)⟩

/-- Recover the primitive records of the complete original chain. -/
noncomputable def originalRetainedMixedPath :=
  polynomialPathEvaluation.inverse.obj originalRetainedMixedChain

/-- The actual evaluation recovers the complete original chain, including its nonflat source and glued endpoint. -/
noncomputable def originalRetainedMixedPath_evaluation :=
  polynomialPathEvaluation.counitIso.app originalRetainedMixedChain

/-- The proper retained comparison acts on both original adjacent edges. -/
theorem original_retained_mixed_raw_adjacent (i : Fin 2) :
    type_of% (retainedRawNestedCoefficient_adjacent identifications names (@kept) inside
      (@trees lower) (@trees upper) polynomials polynomialDatum specializeAtZero originalRetainedMixedPath i) :=
  retainedRawNestedCoefficient_adjacent identifications names (@kept) inside
    (@trees lower) (@trees upper) polynomials polynomialDatum specializeAtZero originalRetainedMixedPath i

/-- The same nonflat proper-retained comparison acts on the original long composite. -/
theorem original_retained_mixed_raw_composite :
    type_of% (retainedRawNestedCoefficient_composite identifications names (@kept) inside
      (@trees lower) (@trees upper) polynomials polynomialDatum specializeAtZero
        originalRetainedMixedPath 0 2 (by decide)) :=
  retainedRawNestedCoefficient_composite identifications names (@kept) inside
    (@trees lower) (@trees upper) polynomials polynomialDatum specializeAtZero
      originalRetainedMixedPath 0 2 (by decide)

end SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample.Indexed
