import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafPath

/-! # Relations in the restricted independent sheaf diagram

## Implementation notes

The theory component follows from the selected relation typing. Compare
all state columns separately on the original diagram.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (trees : DiagramPathTrees P)
    (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
    (fs : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
      (U (P.fixedVertex f)).declarations)
    (ft : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
      (U (P.fixedVertex f)).declarations)
    (fq : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
      (U (P.fixedVertex f)).declarations)
    (es : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (us : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    {T V : Over (Spec (.of k))} (D : IndependentMarkedDiagram P T)

local notation "Qctx" => supportedDiagramSpec P U trees closed fs ft fq es us

open RealizationFamilies PolynomialCandidateNativePins
local notation "Ds" => selectedSheafDiagram P U trees closed fs ft fq es us D

/-- Theorem 8.6, step 5. A lawful independent diagram restricts to
a lawful one under the supports of Construction 7.5. Its quotient
action therefore needs no new preservation assumption. -/
theorem selectedSheafRelations (law : D.OriginalRelations) : (Ds).OriginalRelations := by
  intro r
  apply nativeColumns_ext
  · rw [originalSheafPath_base, originalSheafPath_base]
    apply ObjectProperty.hom_ext
    exact (Theory.ofInterpretation_eq_iff _ _).2 ((Qctx).relationTyping r)
  intro N
  funext x
  apply retainedColumn_injective P U trees closed fs ft fq es us D N (P.shape.target r)
  rw [selectedSheafPath, selectedSheafPath]
  exact congrArg (fun f => PolynomialCandidateNativePins.map N f
    (retainedColumn P U trees closed fs ft fq es us D N (P.shape.source r) x)) (law r)

/-- Theorem 8.6, step 5. If all sorts are retained, each original
column is tested. Forgetting operations or Laws in such a context
cannot repair a failed state equation of Definition 8.5. -/
theorem selectedSheafRelations_iff_of_sorts
    (all : ∀ (v : P.shape.Vertex) (s : (P.signature v).SortType),
      Declaration.sort s ∈ (U v).declarations) :
    (Ds).OriginalRelations ↔ D.OriginalRelations := by
  refine ⟨?_, selectedSheafRelations P U trees closed fs ft fq es us D⟩
  intro h r
  apply nativeColumns_ext
  · rw [originalSheafPath_base, originalSheafPath_base]
    apply ObjectProperty.hom_ext
    exact (Theory.ofInterpretation_eq_iff _ _).2 (P.relationTyping r)
  intro N
  funext ⟨s, x⟩
  let y : Points N ((Ds).originalVertex (P.shape.source r)) := ⟨⟨s, all _ s⟩, x⟩
  exact (selectedSheafPath P U trees closed fs ft fq es us D N (P.shape.left r) y).symm.trans
    ((congrArg (fun f => retainedColumn P U trees closed fs ft fq es us D N (P.shape.target r)
      (PolynomialCandidateNativePins.map N f y)) (h r)).trans
        (selectedSheafPath P U trees closed fs ft fq es us D N (P.shape.right r) y))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
