import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAffinePathReadout

/-! # Extract the local chart core from independently supplied framed native operations -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitChartCore

open AlgebraicGeometry CategoryTheory MvPolynomial PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}
    (N : NaturalDiagramData P R)

/-- Apply the Law of the recovered natural vertex to discharge each coefficient equation of
Definition 8.5. -/
private theorem vertexResidual (v : P.shape.Vertex) (l : P.LawName v) (j) (ν) :
    coeff ν ((P.equation v l).residual (N.readout.vertex v) j) = 0 := by
  have vertex : N.readout.vertex v = (N.models v).val := N.readout_recovers_vertex v
  rw [vertex]
  exact (equationTheory_holds_all_iff_coeff_zero (P.equation v) (N.models v).val).1
    (N.models v).property l j ν

/-- Read preservation of operations and quantities by a natural edge as the two families of
residuals in Definition 8.5. -/
private theorem mixedResiduals (e : P.shape.Edge) :
    (∀ f j ν, coeff ν (totalStructureLinearResidual (P.interpretation e)
      (N.readout.vertex e.1) (N.readout.vertex e.2.1) (N.readout.matrices e) f j) = 0) ∧
    (∀ f j ν, coeff ν (quantityStructureLinearResidual (P.interpretation e)
      (N.readout.vertex e.1) (N.readout.vertex e.2.1) (N.readout.matrices e) f j) = 0) := by
  have vertex (v : P.shape.Vertex) : N.readout.vertex v = (N.models v).val := N.readout_recovers_vertex v
  rw [vertex e.1, vertex e.2.1]
  change (∀ f j ν, coeff ν (totalStructureLinearResidual (P.interpretation e)
      (N.models e.1).val (N.models e.2.1).val (N.edge e).val.matrices f j) = 0) ∧
    (∀ f j ν, coeff ν (quantityStructureLinearResidual (P.interpretation e)
      (N.models e.1).val (N.models e.2.1).val (N.edge e).val.matrices f j) = 0)
  apply (linearPreservesAll_iff_coeff_zero (P.interpretation e)
    (N.models e.1) (N.models e.2.1) (N.edge e).val.matrices).1
  rw [NaturalLinearStateFamily.toNatural_matrices]
  exact (N.edge e).property

/-- The naturally evaluated local operations determine each finite array
residual. The named relation entries remain precisely those of the same arrays. -/
noncomputable def ofNaturalReadout
    (relation : ∀ (r : P.shape.RelationName) s i j,
      diagramPathMatrix P N.readout.matrices (P.shape.left r) s i j =
        diagramPathMatrix P N.readout.matrices (P.shape.right r) s
          (Fin.cast (congrArg (P.rank (P.shape.target r)) (congrFun (P.relationTyping r).onSort_eq s)) i) j) :
    ExplicitChartCore P R where
  data := N.readout
  law := vertexResidual N
  total e := (mixedResiduals N e).1
  quantity e := (mixedResiduals N e).2
  shared e := (fixesSharedSorts_iff_fixedMatrices (P.sharedSorts e) (P.sharedRanks e) (N.edge e).val).1 (N.shared e)
  relation := relation

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitChartCore
