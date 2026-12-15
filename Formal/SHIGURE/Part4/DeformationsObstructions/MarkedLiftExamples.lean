import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftObstruction
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareExamples

/-!
# A constant equation in a marked family (Theorem 12.2)

Over the same reduction from integers modulo four to integers modulo two,
retain every original equation, operation, fixed reduct and unit condition.
Adjoining the equation 2 = 0 changes the lifting obstruction.
-/

noncomputable section
namespace SHIGURE.MarkedLift
open SemanticChanges.CompletionCandidates ConstrainedChanges SquareZero

variable (P : PolynomialDiagramSpec ℤ)

/-- Add a single constraint without changing the original diagram coordinates. -/
def withTwo : PolynomialDiagramSpec ℤ :=
  { P with
    EquationName := Option P.EquationName
    equationFinite := inferInstance
    extraEquation := fun i => match i with
      | none => 2
      | some j => P.extraEquation j }

/-- Keep the same models, arrows and parameters. -/
private def retained (D : SemanticDiagram P (ZMod 2)) : NaturalDiagramData (withTwo P) (ZMod 2) where
  models := D.models
  bounds := D.bounds
  edge := D.edge
  shared := D.shared
  parameters := D.parameters

/-- The extra equation introduces no new chart coordinates. -/
private theorem retained_coordinates (D : SemanticDiagram P (ZMod 2)) :
    (retained P D).coordinates = D.coordinates := by
  funext i
  rcases i with ⟨v, c⟩ | ⟨e, t⟩ | ⟨p, j⟩ <;> rfl

/-- All the original data satisfy the extra constraint in the residue field. -/
def withTwoSolution (D : SemanticDiagram P (ZMod 2)) : SemanticDiagram (withTwo P) (ZMod 2) where
  toNaturalDiagramData := retained P D
  relations := D.relations
  fixed := D.fixed
  equations i := by
    rw [retained_coordinates]
    change Option P.EquationName at i
    cases i with
    | some j => exact D.equations j
    | none =>
      change MvPolynomial.aeval _ (2 : MvPolynomial P.Coordinate ℤ) = (0 : ZMod 2)
      rw [map_ofNat]
      decide
  units i := by
    rw [retained_coordinates]
    exact D.units i

/-- The same extra condition precludes every lift in the larger ring. -/
theorem withTwo_empty : IsEmpty (SemanticDiagram (withTwo P) (ZMod 4)) := by
  refine ⟨fun E => ?_⟩
  have h := E.equations none
  change MvPolynomial.aeval E.coordinates (2 : MvPolynomial P.Coordinate ℤ) = (0 : ZMod 4) at h
  rw [map_ofNat] at h
  exact (by decide : (2 : ZMod 4) ≠ 0) h

/-- The reduction in this pair of marked lifting tests is surjective. -/
theorem surjective_modTwo : Function.Surjective modTwo :=
  ZMod.castHom_surjective (by decide : 2 ∣ 4)

/-- The original reduction lifts and has zero obstruction, whereas the
same marked data with the extra constraint have nonzero obstruction. -/
theorem contrast (E : SemanticDiagram P (ZMod 4)) :
    let D := (semanticDiagramCoefficientFunctor (P := P) modTwo).obj E
    obstruction P D modTwo surjective_modTwo = 0 ∧
      obstruction (withTwo P) (withTwoSolution P D) modTwo surjective_modTwo ≠ 0 := by
  intro D
  rw [obstruction_zero_iff _ _ _ _ four_square, Ne, obstruction_zero_iff _ _ _ _ four_square]
  exact ⟨⟨E, rfl⟩, fun ⟨F⟩ => (withTwo_empty P).false F.val⟩

end SHIGURE.MarkedLift
