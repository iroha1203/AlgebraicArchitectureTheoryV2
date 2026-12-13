import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramCoefficients
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCandidateChartNaturality

/-! # Naturality of the affine chart with vertex Laws -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates
  FinitePolynomialCandidateBaseChange

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {P : PolynomialDiagramSpec k} (L : DiagramLaws P)

/-- Specializing the compiled chart along an arbitrary coefficient map
recovers the original change of all independent data, including parameters. -/
theorem ringPoints_natural (b : R →ₐ[k] S) (p : L.compile.chart.CoordinateRing →ₐ[k] R) :
    (semanticDiagramCoefficientFunctor b).obj (L.ringPoints p).val =
      (L.ringPoints (b.comp p)).val := by
  change (semanticDiagramCoefficientFunctor b).obj (L.forget (L.compile.ringPointSemanticEquiv p)) =
    L.forget (L.compile.ringPointSemanticEquiv (b.comp p))
  rw [← L.forget_change, ringPointSemanticEquiv_natural]

end SHIGURE.ConstrainedChanges.DiagramLaws
