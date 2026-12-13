import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticFramesSelect
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExtractMarkedCandidate

/-! # Selection in the original recorded frames of Theorem 8.6

## Implementation notes

Apply the same frame maps in both directions at the uncompiled
diagram. Reframing the selected diagram would change the coordinate
entries of Definition 8.5 and could break their prescribed values.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} (L : DiagramLaws P)
  (K : ∀ v, Set (L.Name v)) (d : OriginalExtraCoordinates P T)

local notation "M" => select L K

variable (A : IndependentMarkedDiagram L.compile T)
  {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left}

/-- The same chart on the selected object, over the same morphism. -/
def moveFrame (a : A.OriginalAffineTest q) :
    ((M).mark (L.unmark A)).OriginalAffineTest q :=
  (M).frames (L.unmark A) ((L.frames (L.unmark A)).symm a)

/-- Actual extra and prescribed scalar data remain valid on this chart. -/
theorem moveFrame_valid (a : A.OriginalAffineTest q)
    (h : A.HasOriginalExtrasOn (L.labels d) a) :
    ((M).mark (L.unmark A)).HasOriginalExtrasOn ((M).labels d) (L.moveFrame K A a) := by
  apply L.frames_select K d (L.unmark A)
  rw [Equiv.apply_symm_apply]
  exact h

/-- The selected model uses the original entries on every coordinate,
including all vertex arrays, the rectangular matrices and parameters. -/
theorem moveFrame_coordinates (a : A.OriginalAffineTest q) :
    (OriginalAffineTest.readout _ (L.moveFrame K A a)).coordinates =
      (OriginalAffineTest.readout A a).coordinates := by
  let b := (L.frames (L.unmark A)).symm a
  refine ((M).frames_coordinates (L.unmark A) b).trans ?_
  have h := L.frames_coordinates (L.unmark A) b
  dsimp only [b] at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end SHIGURE.ConstrainedChanges.DiagramLaws
