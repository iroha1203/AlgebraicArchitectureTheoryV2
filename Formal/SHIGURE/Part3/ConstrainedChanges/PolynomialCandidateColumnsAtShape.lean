import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedNativeMap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePresentNativeArrow
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafRelations
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedExecution

/-! # Selected columns on a common presentation in Theorem 8.6

## Implementation notes

The source and target diagrams may use distinct copies of the same
shape. Transport the columns along exactly the given equalities.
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
local notation "z" => cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v

/-- Vertex lemma for Definition 8.5. The common shape equality identifies the object on which to
read columns of the independent sheaf diagram. -/
theorem nativeVertex_atShape :
    (independentDiagramAtShape same D law).obj w = D.originalVertex z := by
  cases same
  rfl

/-- Restriction lemma for Theorem 8.6. Aligning the shape after the supported reduct of Construction
7.5 recovers the vertex used for selected columns. -/
theorem selectedNativeVertex_atShape :
    (independentDiagramAtShape (P := Qctx) same (Ds) smallLaw).obj w =
      selectedNativeVertex U D z := by
  cases same
  rfl

/-- Theorem 8.6. Include the actual selected columns in those of the
original diagram on the common shape of Definition 8.5. -/
def columnsAtShape (M : T.left.Modules) :
    Points M ((independentDiagramAtShape (P := Qctx) same (Ds) smallLaw).obj w) →
      Points M ((independentDiagramAtShape same D law).obj w) :=
  presentNativeColumns (nativeVertex_atShape P D law S same v)
    (selectedNativeVertex_atShape P U trees closed fs ft fq es us D law S same v) M
    (selectedNativeColumn U D z M)

/-- Injectivity lemma for Theorem 8.6. Eliminating the common shape equality reduces equality
detection to the embedding of retained labelled columns. -/
theorem columnsAtShape_injective (M : T.left.Modules) :
    Function.Injective (columnsAtShape P U trees closed fs ft fq es us D law S same v M) := by
  cases same
  simp only [columnsAtShape, presentNativeColumns, eqToHom_refl, PolynomialCandidateNativePins.map_id,
    Function.id_comp, Function.comp_id]
  exact retainedColumn_injective P U trees closed fs ft fq es us D M v

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
