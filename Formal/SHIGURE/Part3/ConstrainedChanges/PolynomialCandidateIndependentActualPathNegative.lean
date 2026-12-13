import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentActualPathExample

/-! # An actual original generator change violates the same named parallel paths -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateNativeDescentGate
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Select the unchanged collapse as the left side of the named parallel-path relation of Definition
8.5. -/
private noncomputable abbrev firstEdge : P.shape.Edge := ⟨.source, .target, leftGenerator⟩

/-- Select the right generator whose replacement by the identity tests the same relation of
Definition 8.5. -/
private noncomputable abbrev secondEdge : P.shape.Edge := ⟨.source, .target, rightGenerator⟩

/-- Read the Boolean label of a parallel generator so the Definition 8.5 test changes only the right
action. -/
private def generatorSide (e : P.shape.Edge) : Bool :=
  (show PLift (e.1 = Vertex.source ∧ e.2.1 = Vertex.target) × Bool from e.2.2).2

/-- Keep the original nonlinear models and the first collapse. Only the
second original generator changes to the actual identity on the same model. -/
noncomputable def changedDiagram : IndependentMarkedDiagram P integral where
  model := diagram.model
  edge e := match generatorSide e with
    | false => generator e
    | true => SheafPolynomialHom.toIdentityChange (𝟙 SheafPolynomialTwoThreeDescentExamples.globalModel)
  fixedMark := diagram.fixedMark
  sharedFrame := diagram.sharedFrame
  sharedComm _ s h := (Set.notMem_empty s h).elim
  parameter := diagram.parameter

/-- Apply the sole named relation of the test shape to force equality of the two generator images
under Definition 8.5. -/
private theorem parallelGenerators_eq {C : Type*} [Category* C]
    (F : shape.Vertex ⥤q C) (h : shape.RespectsRelations (Paths.lift F)) :
    F.map leftGenerator = F.map rightGenerator :=
  (Paths.lift_toPath F leftGenerator).symm.trans
    ((h ()).trans (Paths.lift_toPath F rightGenerator))

/-- Project equal total arrows to their dependent fibers to compare the two state actions in the
Definition 8.5 test. -/
private theorem fiber_heq {X : Scheme} {U V : TotalCategory (sheafPolynomialDiagramSemantics X)}
    {a b : U ⟶ V} (h : a = b) : HEq a.fiber b.fiber := by
  cases h
  rfl

/-- Evaluate on the nonzero unit point of the integral line to refute the state equality forced by
the relation of Definition 8.5. -/
private theorem state_zero_ne_id : (0 : line ⟶ line) ≠ 𝟙 line := by
  intro h
  let F := Scheme.Modules.pullback (𝟙 base)
  let p : ModulePoint line (𝟙 base) := SheafPolynomialBasicExamples.unitPoint
  have e := congrArg (fun f : line ⟶ line => p ≫ F.map f) h
  change p ≫ F.map (0 : line ⟶ line) = p ≫ F.map (𝟙 line) at e
  rw [F.map_zero, F.map_id, Limits.comp_zero, Category.comp_id] at e
  exact SheafPolynomialBasicExamples.unitPoint_ne_zero e.symm

/-- The altered original action fails the same named relation before
forming the quotient. On the actual state sort its two images are zero
and the identity on the original integral module sheaf. -/
theorem changedDiagram_not_originalRelations : ¬ changedDiagram.OriginalRelations := by
  intro law
  let F := changedDiagram.originalEdges
  have arrows : F.map leftGenerator = F.map rightGenerator :=
    parallelGenerators_eq F law
  have fibers : (F.map leftGenerator).fiber = (F.map rightGenerator).fiber :=
    eq_of_heq (fiber_heq arrows)
  let classify := LocallyFreePolynomialModels.boundedChangeHomEquiv (P.interpretation firstEdge)
    (changedDiagram.model firstEdge.1) (changedDiagram.model firstEdge.2.1)
  have left := changedDiagram.originalEdges_raw firstEdge
  have right := changedDiagram.originalEdges_raw secondEdge
  have changed : changedDiagram.edge firstEdge = changedDiagram.edge secondEdge :=
    left.symm.trans ((congrArg classify.symm fibers).trans right)
  have state := congrArg (fun h => h.onSort SortName.state) changed
  change (0 : line ⟶ line) = 𝟙 line at state
  exact state_zero_ne_id state

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample
