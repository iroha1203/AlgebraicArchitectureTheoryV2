import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverData
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointGlobalRecovery

/-! # Recovery of the original quadratic execution on both cover members -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples

/-- The generated global execution on the original quadratic category. -/
def originalCoverExecution : quadraticSpec.shape.Execution ⥤
    TotalCategory (sheafPolynomialDiagramSemantics integralTest.left) :=
  originalPairwise.originalDescendedDiagram

/-- At D(2) and D(3), the generated execution recovers the same original
    affine chart construction after pullback to the cover member. -/
def originalCoverRecovery (r : localCover.I₀) :
    originalCoverExecution ⋙ nativePolynomialPullback (localCover.f r) ≅
      originalPairwise.originalAffineChartDiagram r ⋙
        nativePolynomialPullback (localCover.X r).toSpecΓ :=
  originalPairwise.originalDescendedChartRecovery r

/-- The global execution uses the model generated from its original geometric
    GL on the single quadratic vertex. -/
theorem originalCoverExecution_vertex :
    originalCoverExecution.obj ((Quotient.functor quadraticSpec.shape.NamedRelation).obj ()) =
      ⟨polynomialCandidateVertexTheory quadraticSpec (),
        LocallyFreePolynomialModels.ofBounded (originalPairwise.globalModel ())⟩ :=
  originalPairwise.originalDescendedDiagram_obj ()

/-- Both original generators of the quadratic chart are the mixed arrows
    descended on that very vertex of the generated global execution. -/
theorem originalCoverExecution_generator (e : quadraticSpec.shape.Edge) :
    originalCoverExecution.map ((Quotient.functor quadraticSpec.shape.NamedRelation).map e.2.2.toPath) =
      (originalPairwise.localDiagram.descendedEdges originalPairwise.originalPointLocalLaws).map
        e.2.2 :=
  originalPairwise.originalDescendedDiagram_generator e

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
