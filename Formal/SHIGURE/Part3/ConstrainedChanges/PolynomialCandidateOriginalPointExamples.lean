import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAffinePathRelations
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateBoundedPullbackRecovery
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCandidateExamples
import Mathlib.Data.ZMod.Basic

/-! # Affine realization of the original quadratic diagram chart

The populated original point recovers the quadratic semantic diagram and
its chart coordinates. Its two named inverse equations hold for the actual
sheaf path action, and the original generators commute with pullback along reduction modulo three.
The state-doubling array is rejected by the same chart's quadratic quantity.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointLocal.OriginalPiExamples

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open PolynomialCandidatePointPairwise PolynomialCandidatePointOverlap

/-- The actual independent model produced by the original point. -/
private abbrev pointData := native quadraticSpec quadraticChartPoint

/-- The bounded sheaf readout recovers the independently given quadratic diagram. -/
theorem originalSemantic_recovers :
    semantic quadraticSpec quadraticChartPoint = quadraticSemantic :=
  (semantic_recovers quadraticSpec quadraticChartPoint).trans
    ((congrArg (fun c : CandidateDiagram quadraticSpec ℤ => c.toSemantic)
      chartPoint_recovers_candidate).trans
      (SemanticDiagram.toCandidate_toSemantic quadraticSemantic))

/-- The full readout returns the original point of the specified finite chart. -/
theorem originalPoint_recovers :
    quadraticSpec.chartPointCandidateEquiv.symm
      (candidate quadraticSpec quadraticChartPoint) = quadraticChartPoint :=
  point_recovers quadraticSpec quadraticChartPoint

/-- Both original inverse relations hold in the actual sheaf path action. -/
theorem originalPointNamedRelations :
    quadraticSpec.shape.RespectsRelations (realizedPaths quadraticSpec pointData) :=
  realizedPaths_relations quadraticSpec
    (quadraticSpec.chartPointCandidateEquiv quadraticChartPoint).toSemantic

/-- Reduce the coefficients of the original integer chart modulo three. -/
private abbrev coefficientMap : Spec (.of (ZMod 3)) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 3)))

/-- The original graph reader uses the bounded sheaf arrow of this same chart. -/
theorem originalPointGenerator_readout (e : quadraticSpec.shape.Edge) :
    (realizedEdges quadraticSpec pointData).map e.2.2 =
      boundedSheafPolynomialPrimitiveEdge (S := polynomialCandidateVertexTheory quadraticSpec e.1)
        (T := polynomialCandidateVertexTheory quadraticSpec e.2.1)
        (quadraticSpec.interpretation e) (Realization.model pointData e.1)
        (Realization.model pointData e.2.1) (Realization.edge pointData e) := rfl

/-- The actual forward and inverse generators of this same point satisfy
the whole recovery square modulo three with their two pulled vertex comparisons. -/
theorem originalPointGeneratorSquare (e : quadraticSpec.shape.Edge) :
    let S := polynomialCandidateVertexTheory quadraticSpec e.1
    let T := polynomialCandidateVertexTheory quadraticSpec e.2.1
    let A := Realization.model pointData e.1
    let B := Realization.model pointData e.2.1
    let H := Realization.edge pointData e
    let X := Spec (.of ℤ)
    let Y := Spec (.of (ZMod 3))
    let U : SemanticChanges.TotalCategory (sheafPolynomialDiagramSemantics X) :=
      ⟨S, LocallyFreePolynomialModels.ofBounded A⟩
    let V : SemanticChanges.TotalCategory (sheafPolynomialDiagramSemantics X) :=
      ⟨T, LocallyFreePolynomialModels.ofBounded B⟩
    let C : SemanticChanges.TotalCategory (sheafPolynomialDiagramSemantics Y) :=
      ⟨S, LocallyFreePolynomialModels.ofBounded (A.pullback coefficientMap)⟩
    let D : SemanticChanges.TotalCategory (sheafPolynomialDiagramSemantics Y) :=
      ⟨T, LocallyFreePolynomialModels.ofBounded (B.pullback coefficientMap)⟩
    nativeWholeRecoveryFormula (Y := Y)
      (U := (nativePolynomialPullback coefficientMap).obj U)
      (V := (nativePolynomialPullback coefficientMap).obj V) (C := C) (D := D)
      ((nativePolynomialPullback coefficientMap).map (X := U) (Y := V)
        (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T)
          (quadraticSpec.interpretation e) A B H))
      (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T)
        (quadraticSpec.interpretation e) (A.pullback coefficientMap) (B.pullback coefficientMap)
        (H.pullback coefficientMap))
      (boundedPullbackVertexIso (S := S) coefficientMap A)
      (boundedPullbackVertexIso (S := T) coefficientMap B) :=
  boundedGeneratorPullbackSquare (S := polynomialCandidateVertexTheory quadraticSpec e.1)
    (T := polynomialCandidateVertexTheory quadraticSpec e.2.1) coefficientMap
    (quadraticSpec.interpretation e) (Realization.model pointData e.1)
    (Realization.model pointData e.2.1) (Realization.edge pointData e)

/-- The original state-doubling raw H cannot be read from any realized point
    of this same quadratic chart. -/
theorem originalBadRaw_rejected :
    ¬ ∃ x : quadraticSpec.chart.Point (R := ℤ),
      PolynomialCandidateFullObject.rawData (R := ℤ) quadraticSpec
        (Realization.model (native quadraticSpec x)) (Realization.edge (native quadraticSpec x))
        (Realization.frame (native quadraticSpec x))
        (Realization.parameter (native quadraticSpec x)) = badRaw := by
  rintro ⟨x, bad⟩
  apply badRaw_not_candidate
  exact ⟨quadraticSpec.chartPointCandidateEquiv x,
    (raw_recovers quadraticSpec x).symm.trans bad⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointLocal.OriginalPiExamples
