import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAffinePathRelations

/-! # The actual affine path equations on the abstract framed readout -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateFullObject

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

variable {k R : Type u} [CommRing k] [CommRing R] (P : PolynomialDiagramSpec k)
    (M : ∀ v, SheafPolynomialModel (Spec (.of R)) (P.theory v) (P.rank v) (P.degree v).toSheaf)
    (H : ∀ e : P.shape.Edge, SheafPolynomialChange (P.interpretation e) (M e.1) (M e.2.1))
    (frame : ∀ v s, Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅ (M v).str.carrier s)
    (parameter : ∀ p : P.Parameter, Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶
      (M (P.parameterVertex p)).str.carrier (P.parameterSort p))
    (shared : ∀ e, fixedMatrices (P.sharedSorts e) (P.sharedRanks e)
      ((rawData P M H frame parameter).matrices e))

/-- Identify the framed carrier map with the extracted edge of Definition 8.5 so its path equations
can be read in coordinates. -/
private theorem generator_readout (e : P.shape.Edge) :
    specFreeChartCarrierNaturalsEquiv (P.rank e.1) (P.rank e.2.1)
      (M e.1).str.carrier (M e.2.1).str.carrier (frame e.1) (frame e.2.1)
      (P.interpretation e).onSort (H e).onSort =
      (PolynomialCandidateFullObject.edge (R := R) P M H frame e).val :=
  (specFreeChartChangeEquiv_carriers (R := R) (S := P.theory e.1) (T := P.theory e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
    (M e.1) (M e.2.1) (frame e.1) (frame e.2.1)
    (P.interpretation e) (H e)).symm

include shared in
/-- The original equations of the actual affine generator action imply
the finite path matrix equalities of its own coordinate readout. The
theorem remains abstract in all supplied models, frames and mixed H. -/
theorem path_matrices (law : P.shape.RespectsRelations (Paths.lift (framedAffineEdges P M H)))
    (r : P.shape.RelationName) :
    ∀ s i j, diagramPathMatrix P (rawData P M H frame parameter).matrices (P.shape.left r) s i j =
      diagramPathMatrix P (rawData P M H frame parameter).matrices (P.shape.right r) s
        (Fin.cast (congrArg (P.rank (P.shape.target r)) (congrFun (P.relationTyping r).onSort_eq s)) i) j := by
  let N : NaturalDiagramData P R := naturalData P M H frame parameter shared
  have read := framedAffinePath_matrix_relations P M H frame N
    (generator_readout P M H frame) law r
  have hN : N.readout = rawData P M H frame parameter :=
    naturalData_readout P M H frame parameter shared
  rw [hN] at read
  exact read

end SHIGURE.ConstrainedChanges.PolynomialCandidateFullObject
