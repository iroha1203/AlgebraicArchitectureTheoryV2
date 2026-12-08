import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentNativePullback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateBoundedPullbackRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent

/-! # The independent original Execution after arbitrary coefficient change -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointOverlap

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)

/-- The pullback comparison respects the whole original action on paths,
including the actual original H along every noninvertible generator. -/
def pullbackOriginalPathIso :
    Paths.lift A.originalEdges ⋙ nativePolynomialPullback f.left ≅
      Paths.lift (A.pullback f).originalEdges :=
  nativePathsRecoveryOfFormula A.originalEdges (A.pullback f).originalEdges
    (nativePolynomialPullback f.left)
    (fun z => boundedPullbackVertexIso (S := polynomialCandidateVertexTheory P z) f.left (A.model z))
    (fun {z w} g => boundedGeneratorPullbackSquare f.left
      (S := polynomialCandidateVertexTheory P z) (T := polynomialCandidateVertexTheory P w)
      (P.interpretation ⟨z, w, g⟩) (A.model z) (A.model w) (A.edge ⟨z, w, g⟩))

/-- Every named relation is preserved on the pulled original generators. -/
theorem pullbackOriginalRelations (law : A.OriginalRelations) :
    (A.pullback f).OriginalRelations := by
  intro rel
  let ε := A.pullbackOriginalPathIso f
  apply (cancel_epi (ε.hom.app (P.shape.source rel))).1
  exact (ε.hom.naturality (P.shape.left rel)).symm.trans
    ((congrArg (fun h => (nativePolynomialPullback f.left).map h ≫ ε.hom.app (P.shape.target rel))
      (law rel)).trans (ε.hom.naturality (P.shape.right rel)))

/-- The induced comparison is natural on the whole original Execution
rather than just its generator quiver. -/
def pullbackOriginalExecutionIso (law : A.OriginalRelations) :
    A.originalExecution law ⋙ nativePolynomialPullback f.left ≅
      (A.pullback f).originalExecution (A.pullbackOriginalRelations f law) :=
  Quotient.natIsoLift P.shape.NamedRelation (A.pullbackOriginalPathIso f)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
