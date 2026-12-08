import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAffinePathRelations
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartFramedRealization

/-! # Decode an explicit original chart directly into a lawful Execution -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitChartCore

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}
    (C : ExplicitChartCore P R)
    (E : ∀ (v : P.shape.Vertex) (_ : (P.signature v).SortType), (Spec (.of R)).Modules)
    (F : ∀ v s, Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅ E v s)

/-- The original chart's own stored matrix relations give native
relations between the sheaf arrows decoded in these same frames. -/
theorem decodedPaths_respectsRelations :
    P.shape.RespectsRelations (Paths.lift (framedAffineEdges P (C.modelOn E F) (C.edgeOn E F))) :=
  framedAffinePaths_relations_of_matrices P (C.modelOn E F) (C.edgeOn E F) F C.naturalData
    (C.edgeOn_readout E F) (by
      rw [C.naturalData_readout]
      exact C.relation)

/-- An explicit lawful chart, interpreted on its chosen free carriers,
determines an action on the entire original named Execution quotient. -/
noncomputable def executionOn :
    P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics (Spec (.of R))) :=
  P.shape.descend (Paths.lift (framedAffineEdges P (C.modelOn E F) (C.edgeOn E F)))
    (C.decodedPaths_respectsRelations E F)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitChartCore
