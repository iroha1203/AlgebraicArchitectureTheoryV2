import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescentCore
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # Parallel generators on the two-chart cover and failure of the overlap equation -/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations

namespace PolynomialCandidateNativeDescentGate
open PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open PolynomialRealizations.SheafPolynomialQuadraticExamples PolynomialRealizations.ActualModelExamples

/-- Two independently named vertices of the original finite parallel-edge presentation. -/
inductive Vertex
  | source
  | target
  deriving DecidableEq, Fintype

/-- The two raw generators exist exactly between the two independently named vertices. -/
local instance vertexQuiver : Quiver Vertex :=
  ⟨fun a b => PLift (a = .source ∧ b = .target) × Bool⟩

/-- Two original parallel generators and one genuinely tested named path relation. -/
def shape : FiniteDiagramPresentation.{0} where
  Vertex := Vertex
  quiver := vertexQuiver
  vertexFinite := inferInstance
  generatorFinite := by
    change Finite (Σ a : Vertex, Σ b : Vertex, PLift (a = .source ∧ b = .target) × Bool)
    infer_instance
  RelationName := Unit
  relationFinite := inferInstance
  source _ := .source
  target _ := .target
  left _ := (Quiver.Path.nil.cons (⟨by constructor <;> rfl⟩, false))
  right _ := (Quiver.Path.nil.cons (⟨by constructor <;> rfl⟩, true))

/-- The original quadratic numerical bounds, in the finite primitive-coordinate vocabulary. -/
def degree : PrimitiveDegreeBounds signature := ⟨quadraticBounds.total, quadraticBounds.quantity⟩

/-- A genuine PolynomialDiagramSpec with its nonempty original Law, two vertices, two generators and a named relation. -/
def spec : PolynomialDiagramSpec ℤ where
  shape := shape
  signature _ := signature
  sortFinite _ := by
    change Finite SortName
    apply Finite.of_surjective (fun i : Fin 3 => if i = 0 then SortName.state else if i = 1 then .parameter else .value)
    intro s
    cases s with
    | state => exact ⟨0, by decide⟩
    | parameter => exact ⟨1, by decide⟩
    | value => exact ⟨2, by decide⟩
  totalFinite _ := by
    change Finite Total
    apply Finite.of_surjective (fun i : Fin 3 => if i = 0 then Total.mix else if i = 1 then .zero else .observe)
    intro f
    cases f with
    | mix => exact ⟨0, by decide⟩
    | zero => exact ⟨1, by decide⟩
    | observe => exact ⟨2, by decide⟩
  quantityFinite _ := by
    change Finite Unit
    infer_instance
  relationEmpty _ := inferInstance
  partialEmpty _ := inferInstance
  LawName _ := Unit
  lawFinite _ := inferInstance
  equation _ := actualEquations
  rank _ _ := 1
  degree _ := degree
  interpretation _ := Interpretation.identity theory
  relationTyping _ := Interpretation.Equivalent.refl _
  sharedSorts _ := ∅
  sharedRanks _ _ h := False.elim h
  FixedBlock := Empty
  fixedBlockFinite := inferInstance
  fixedVertex f := nomatch f
  fixedSignature f := nomatch f
  fixedNames f := nomatch f
  fixedRank f := nomatch f
  fixedRanks f := nomatch f
  fixedData f := nomatch f
  InverseName := Empty
  inverseFinite := inferInstance
  inverseMark f := nomatch f
  Parameter := Empty
  parameterFinite := inferInstance
  parameterVertex f := nomatch f
  parameterSort f := nomatch f
  EquationName := Empty
  equationFinite := inferInstance
  UnitName := Empty
  unitFinite := inferInstance
  extraEquation f := nomatch f
  unitValue f := nomatch f

/-- The actual D(2)/D(3) datum and its noninvertible primitive collapse populate both original generators. -/
def positive : PolynomialCandidateLocalDiagram spec localCover where
  vertex _ := localData
  edge _ := localPrimitiveChange

/-- Equal generator images give equal one-edge path images without reducing concrete native composition. -/
private theorem parallelPathImages {V C : Type*} [Quiver V] [Category C]
    (F : V ⥤q C) {a b : V} (f g : a ⟶ b) (h : F.map f = F.map g) :
    (Paths.lift F).map f.toPath = (Paths.lift F).map g.toPath := by
  rw [Paths.lift_toPath, Paths.lift_toPath]
  exact h

/-- The original shape's whole named-relation condition follows abstractly from its two generator images. -/
private theorem parallelShape_respectsRelations {C : Type*} [Category C]
    (F : Vertex ⥤q C)
    (h : F.map (show Vertex.source ⟶ Vertex.target from (⟨by constructor <;> rfl⟩, false)) =
      F.map (show Vertex.source ⟶ Vertex.target from (⟨by constructor <;> rfl⟩, true))) :
    shape.RespectsRelations (Paths.lift F) := by
  intro relation
  cases relation
  exact parallelPathImages F
    (show Vertex.source ⟶ Vertex.target from (⟨by constructor <;> rfl⟩, false))
    (show Vertex.source ⟶ Vertex.target from (⟨by constructor <;> rfl⟩, true)) h

/-- Preserve the original concrete edge-condition type before whole Laws assembly. -/
private theorem positive_edge_conditions : ∀ e : spec.shape.Edge, PolynomialMixedCompatible
    (spec.equation e.1) (spec.equation e.2.1) (spec.rank e.1) (spec.rank e.2.1)
    (spec.degree e.1).toSheaf (spec.degree e.2.1).toSheaf localCover
    (positive.vertex e.1) (positive.vertex e.2.1) (spec.interpretation e) (positive.edge e) :=
  fun _ => localMixedCompatible

/-- Preserve the original concrete named-relation type on the unchanged actual local paths. -/
private theorem positive_relation_conditions : ∀ r : localCover.I₀,
    spec.shape.RespectsRelations (positive.localPaths r) :=
  fun r => parallelShape_respectsRelations (positive.localEdges r) rfl

/-- Both the original overlap equations and the original parallel-path relation hold on the actual nonidentity local frames. -/
theorem positive_laws : positive.Laws :=
  PolynomialCandidateLocalDiagram.lawsOfConditions (P := spec) (cover := localCover) positive
    positive_edge_conditions positive_relation_conditions

/-- The full independent native generator family is generated from the original actual two-chart input. -/
def positiveEdges := positive.descendedEdges positive_laws

/-- The wrong family keeps all individually legal local models and primitive H, changing only their compatibility. -/
def negative : PolynomialCandidateLocalDiagram spec localCover where
  vertex _ := localData
  edge _ := badLocalPrimitiveChange

/-- The same original D(6) state-square failure rejects this finite native input before descent. -/
theorem negative_not_laws : ¬ negative.Laws := by
  intro law
  exact badMixed_not_compatible (law.edge ⟨.source, .target, ⟨⟨by constructor <;> rfl⟩, false⟩⟩)

end PolynomialCandidateNativeDescentGate

end SHIGURE.ConstrainedChanges
