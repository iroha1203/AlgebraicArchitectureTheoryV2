import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedChartChange

/-! # Inverse entries under the two restrictions of a recorded chart

## Implementation notes

Use the original inverse coordinate on each side, even when
the target chart is a strict refinement of an inverse image.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram


open PolynomialCandidateIndexedExecution

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k} {T V : Over (Spec (.of k))}
    (f : V ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)
    (i : I) (X : RecordedCandidate decl i)
local notation "C" => Sigma.fst X

variable (U : (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
    (trees : DiagramPathTrees (P i))
    (closed : (diagramPathChoices (P i) trees).Closed (fun v => U (show (P i).shape.Vertex from v)))
    (fs : ∀ f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
      (U ((P i).fixedVertex f)).declarations)
    (ft : ∀ f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
      (U ((P i).fixedVertex f)).declarations)
    (fq : ∀ f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
      (U ((P i).fixedVertex f)).declarations)
    (es : ∀ l, (↑((P i).extraEquation l).vars : Set (P i).Coordinate) ⊆ retainedDiagramCoordinates (P i) U)
    (us : ∀ l, (↑((P i).unitValue l).vars : Set (P i).Coordinate) ⊆ retainedDiagramCoordinates (P i) U)

/-- The inverse variables in the selected records of Definition
8.5 use the same coefficient map as their retained entries, for
every supported context and coefficient change in Theorem 8.6. -/
theorem selectedChart_inverse_change (j : (actualAffineTestCover (C).U f.left).I₀)
    (l : (P i).UnitName) :
    let Y := coefficientRecordedObject f decl i X
    let m := actualAffineTestCover_chartIndex (C).U f.left j
    letI : Algebra k (Y.1.U.X j) := (extraTestScalarMap (T := V) (Y.1.U.f j)).toAlgebra
    letI : Algebra k (X.1.U.X m) := (extraTestScalarMap (T := T) (X.1.U.f m)).toAlgebra
    (selectedChart_witness (P i) U trees closed fs ft fq es us ((decl i).pullback f) Y.1 j Y.2).inverse l =
      chartEntryMap (actualAffineTestCover_chartMap (C).U f.left j)
        ((selectedChart_witness (P i) U trees closed fs ft fq es us (decl i) X.1 m X.2).inverse l) :=
  coefficientRecordedObject_inverse f decl i X j l

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
