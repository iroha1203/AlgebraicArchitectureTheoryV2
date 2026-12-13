import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramData

/-! # One-loop presentations and their path actions

A single generator in Definition 8.5 produces paths of every length.
Requiring the loop to act as the identity separates two actions on the integers.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates

open CategoryTheory PolynomialRealizations

namespace FiniteDiagramExamples

/-- One vertex, one loop, and no named equations: only the generators are finite. -/
def oneLoop : FiniteDiagramPresentation.{0} where
  Vertex := PUnit
  quiver := ⟨fun _ _ => PUnit⟩
  vertexFinite := inferInstance
  generatorFinite := by
    change Finite (Σ _ : PUnit, Σ _ : PUnit, PUnit)
    infer_instance
  RelationName := PEmpty
  relationFinite := inferInstance
  source r := nomatch r
  target r := nomatch r
  left r := nomatch r
  right r := nomatch r

/-- Use the single generator of this Definition 8.5 diagram to form paths of arbitrary length at its
unique vertex. -/
local instance : Quiver oneLoop.Vertex := oneLoop.quiver

/-- A path of every natural length in the finite one-loop presentation. -/
def loopPath : ℕ → @Quiver.Path oneLoop.Vertex oneLoop.quiver PUnit.unit PUnit.unit
  | 0 => .nil
  | n + 1 => (loopPath n).cons PUnit.unit

/-- The n-fold loop has length n, retaining arbitrarily long paths in a finite generating
diagram. -/
@[simp] theorem loopPath_length (n : ℕ) : (loopPath n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

/-- The absence of relations allows recovery of the entire original free path. -/
def recoverFreePaths : oneLoop.Execution ⥤ Paths oneLoop.Vertex :=
  oneLoop.descend (𝟭 _) (fun r => nomatch r)

/-- Quotienting this finite presentation retains all arbitrarily long paths. -/
theorem loopExecutions_injective : Function.Injective (fun n =>
    (CategoryTheory.Quotient.functor oneLoop.NamedRelation).map (loopPath n)) := by
  intro n m same
  have paths := congrArg (fun f => recoverFreePaths.map f) same
  have lengths := congrArg Quiver.Path.length paths
  change (loopPath n).length = (loopPath m).length at lengths
  simpa only [loopPath_length] using lengths

/-- Adding one named path equation can identify the loop with the identity. -/
def loopIdentity : FiniteDiagramPresentation.{0} where
  Vertex := oneLoop.Vertex
  quiver := oneLoop.quiver
  vertexFinite := inferInstance
  generatorFinite := inferInstance
  RelationName := PUnit
  relationFinite := inferInstance
  source _ := PUnit.unit
  target _ := PUnit.unit
  left _ := loopPath 1
  right _ := loopPath 0

/-- The independent path action with the identity generator. -/
def identityAction : Paths loopIdentity.Vertex ⥤ Type :=
  Paths.lift { obj := fun _ => ℤ, map := fun _ => id }

/-- The independent path action that increments integers on the one loop. -/
def incrementAction : Paths loopIdentity.Vertex ⥤ Type :=
  Paths.lift { obj := fun _ => ℤ, map := fun _ x => x + 1 }

/-- The actual identity action satisfies the specified generator relation. -/
theorem identityAction_respects : loopIdentity.RespectsRelations identityAction := by
  intro r
  cases r
  rfl

/-- An arbitrary generator action need not satisfy the specified relation. -/
theorem incrementAction_not_respects : ¬ loopIdentity.RespectsRelations incrementAction := by
  intro h
  have atZero := congrFun (h PUnit.unit) (0 : ℤ)
  change (0 : ℤ) + 1 = 0 at atZero
  norm_num at atZero

end FiniteDiagramExamples

end SHIGURE.SemanticChanges.CompletionCandidates
