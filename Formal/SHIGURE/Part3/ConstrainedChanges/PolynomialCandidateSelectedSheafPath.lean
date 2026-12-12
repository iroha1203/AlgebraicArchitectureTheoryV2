import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafColumns

/-! # All selected paths of an independent marked diagram

## Implementation notes

Compare both actions after embedding columns. Induction uses the
composition law of the native action before taking any path quotient.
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
variable (M : T.left.Modules)

local notation "ιcol" => retainedColumn P U trees closed fs ft fq es us D M

/-- Theorem 8.6, step 5. Along any path of Definition 8.5 every
retained column sees the original state maps in their original order. -/
theorem selectedSheafPath {a b : P.shape.Vertex} (p : Quiver.Path a b)
    (x : Points M ((Ds).originalVertex a)) :
    (ιcol) b (PolynomialCandidateNativePins.map M ((Paths.lift (Ds).originalEdges).map p) x) =
      PolynomialCandidateNativePins.map M ((Paths.lift D.originalEdges).map p) ((ιcol) a x) := by
  induction p with
  | nil =>
    change (ιcol) a (PolynomialCandidateNativePins.map M (𝟙 _) x) =
      PolynomialCandidateNativePins.map M (𝟙 _) _
    rw [PolynomialCandidateNativePins.map_id, PolynomialCandidateNativePins.map_id]
    rfl
  | @cons b c p g ih =>
    change (ιcol) c (PolynomialCandidateNativePins.map M
      (((Paths.lift (Ds).originalEdges).map p) ≫ (Ds).originalEdges.map g) x) =
      PolynomialCandidateNativePins.map M
        (((Paths.lift D.originalEdges).map p) ≫ D.originalEdges.map g) _
    rw [PolynomialCandidateNativePins.map_comp, PolynomialCandidateNativePins.map_comp,
      Function.comp_apply, Function.comp_apply, ← ih]
    generalize PolynomialCandidateNativePins.map M ((Paths.lift (Ds).originalEdges).map p) x = y
    obtain ⟨s, r⟩ := y
    rw [originalEdge_column M (Ds) ⟨b, c, g⟩]
    exact (originalEdge_column M D ⟨b, c, g⟩ s.val r).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
