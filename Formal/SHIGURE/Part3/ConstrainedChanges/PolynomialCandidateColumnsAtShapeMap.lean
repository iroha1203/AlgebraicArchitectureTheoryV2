import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateColumnsAtShape

/-! # Execution on the retained sheaf columns

## Implementation notes

Compare the two path actions on the common shape. Every arrow of
the original quotient is represented by an actual path.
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
open PolynomialCandidateIndexedExecution
variable (law : D.OriginalRelations) (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex)
local notation "smallLaw" => selectedSheafRelations P U trees closed fs ft fq es us D law
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v

/-- Theorem 8.6, step 5. The embedding of the selected columns
intertwines the complete quotient actions of Definition 8.5. -/
theorem columnsAtShape_map (b : S.Vertex)
    (f : w ⟶ (Quotient.functor S.NamedRelation).obj b)
    (M : T.left.Modules)
    (x : Points M ((independentDiagramAtShape (P := Qctx) same (Ds) smallLaw).obj w)) :
    columnsAtShape P U trees closed fs ft fq es us D law S same b M
      (PolynomialCandidateNativePins.map M
        ((independentDiagramAtShape (P := Qctx) same (Ds) smallLaw).map f) x) =
      PolynomialCandidateNativePins.map M ((independentDiagramAtShape same D law).map f)
        (columnsAtShape P U trees closed fs ft fq es us D law S same v M x) := by
  obtain ⟨p, rfl⟩ := (Quotient.functor S.NamedRelation).map_surjective f
  cases same
  simp only [columnsAtShape, presentNativeColumns, eqToHom_refl, PolynomialCandidateNativePins.map_id,
    Function.id_comp, Function.comp_id]
  change selectedNativeColumn U D b M
    (PolynomialCandidateNativePins.map M
      (((Ds).originalExecution smallLaw).map ((Quotient.functor (Qctx).shape.NamedRelation).map p)) x) =
    PolynomialCandidateNativePins.map M
      ((D.originalExecution law).map ((Quotient.functor P.shape.NamedRelation).map p))
      (selectedNativeColumn U D v M x)
  rw [originalExecution_path, originalExecution_path]
  exact selectedSheafPath P U trees closed fs ft fq es us D M p x

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
