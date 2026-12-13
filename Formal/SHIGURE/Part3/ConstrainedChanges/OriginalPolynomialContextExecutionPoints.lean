import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialExecutionRecords
import Mathlib.CategoryTheory.PathCategory.MorphismProperty
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedContextFunctor

/-! # Supported-context comparison on the original polynomial Execution diagrams -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialSupportedTerminals
  PolynomialIndexedOriginalDiagrams

section ExecutionGenerator
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k) (D : SemanticDiagram P R)
  (K : Type u) [CommRing K] [Algebra R K]

/-- Applying the existing points functor to an Execution generator gives
the chart map of the exact original native arrow at that generator. -/
private theorem originalPolynomialExecutionGenerator_points (e : P.shape.Edge) :
    ((originalPolynomialExecutionDiagram P D ⋙ PolynomialIndexedPoints.functor K).map
      ((CategoryTheory.Quotient.functor P.shape.NamedRelation).map e.2.2.toPath)) =
      PolynomialIndexedPoints.map K (edgeAtShape P P.shape rfl D e) :=
  congrArg (fun f : totalAtShape P P.shape rfl D e.1 ⟶ totalAtShape P P.shape rfl D e.2.1 =>
    PolynomialIndexedPoints.map K f)
    (originalPolynomialExecutionGenerator_edgeAtShape P D e)

end ExecutionGenerator

section ContextPoints
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆
    retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆
    retainedDiagramCoordinates P U)
  (D : SemanticDiagram P R) (K : Type u) [CommRing K] [Algebra R K]

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "Cdata" => diagramContextSemantic P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport D
local notation "quotient" => CategoryTheory.Quotient.functor P.shape.NamedRelation
local notation "selectedPoints" =>
  originalPolynomialExecutionDiagram Cspec Cdata ⋙ PolynomialIndexedPoints.functor K
local notation "originalPoints" =>
  originalPolynomialExecutionDiagram P D ⋙ PolynomialIndexedPoints.functor K

/-- Each actual selected Execution vertex reads its original chart
inclusion, retaining every vector at its original retained sort. -/
private def originalPolynomialContextExecutionPointComponent (v : P.shape.Vertex) :
    (selectedPoints).obj ((quotient).obj v) ⟶ (originalPoints).obj ((quotient).obj v) :=
  diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport P.shape rfl D K v

local notation "component" => originalPolynomialContextExecutionPointComponent P U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K

/-- The original supported chart square at a generator is the square of
the actual selected and original Execution point maps. -/
private theorem originalPolynomialContextExecutionGenerator_square
    {v w : P.shape.Vertex} (e : v ⟶ w) :
    (selectedPoints).map ((quotient).map e.toPath) ≫ component w =
      component v ≫ (originalPoints).map ((quotient).map e.toPath) := by
  funext x
  change component w (((selectedPoints).map ((quotient).map e.toPath)) x) =
    ((originalPoints).map ((quotient).map e.toPath)) (component v x)
  have selected : (selectedPoints).map ((quotient).map e.toPath) =
      PolynomialIndexedPoints.map K (edgeAtShape Cspec P.shape rfl Cdata ⟨v,w,e⟩) :=
    originalPolynomialExecutionGenerator_points Cspec Cdata K ⟨v,w,e⟩
  have original : (originalPoints).map ((quotient).map e.toPath) =
      PolynomialIndexedPoints.map K (edgeAtShape P P.shape rfl D ⟨v,w,e⟩) :=
    originalPolynomialExecutionGenerator_points P D K ⟨v,w,e⟩
  rw [selected, original]
  exact diagramContextEdgePointsAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport P.shape rfl D K ⟨v,w,e⟩ x

/-- The native supported context and the original record have commuting
labelled-state maps on all ordinary paths and hence on the actual Execution
category, at every coefficient test algebra. -/
def originalPolynomialContextExecutionPoints : selectedPoints ⟶ originalPoints :=
  CategoryTheory.Quotient.natTransLift P.shape.NamedRelation
    (Paths.liftNatTrans (F := quotient ⋙ selectedPoints) (G := quotient ⋙ originalPoints)
      component (fun {_ _} e =>
        originalPolynomialContextExecutionGenerator_square P U trees closed fixedSorts fixedTotals
          fixedQuantities extraSupport unitSupport D K e))

end ContextPoints
end SHIGURE.ConstrainedChanges
end
