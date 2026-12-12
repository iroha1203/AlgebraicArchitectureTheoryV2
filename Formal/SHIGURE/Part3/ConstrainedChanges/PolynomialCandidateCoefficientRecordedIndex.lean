import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedArrow
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixEvaluation

/-! # The exact translation of each pulled matrix arrow

## Implementation notes

The component comparisons occur over identity arrows. Project
naturality onto the original index groupoid to read the arrow
without relying on faithfulness of the action on the columns.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J U
local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid J pulled
local notation "E" => recordedMatrixLocusEquivalence J decl
local notation "F" => recordedMatrixLocusEquivalence J pulled

/-- Projecting the coefficient square in Theorem 8.6 leaves two
identity translations from the counits, which cancel in the index groupoid. -/
private theorem removeIdentities {a b : I} {i j : a ⟶ b} {u : a ⟶ a} {v : b ⟶ b}
    (square : i ≫ v = u ≫ j) (left : u = 𝟙 a) (right : v = 𝟙 b) : i = j := by
  simpa only [left, right, Category.id_comp, Category.comp_id] using square

/-- Every pulled arrow in Theorem 8.6 has the same original
translation as the given matrix comparison of Definition 8.5. -/
theorem coefficientRecorded_index (X Y : Σ i, RecordedCandidate decl i)
    (a : RecordedMatrixHom J decl X Y) :
    (coefficientRecordedArrow J f decl X Y a).1 = a.1 := by
  letI := G
  letI := H
  letI := M
  letI := N
  let b := coefficientRecordedArrow J f decl X Y a
  have natural := coefficientRecordedArrow_square J f decl X Y a
  let source := (F).functor.obj (coefficientRecordedFamily f decl X)
  let dest := (coefficientLocus J f decl).obj ((E).functor.obj Y)
  have eqn := congrArg (fun h : source ⟶ dest => h.hom.val.index) natural
  have lhs := recordedMatrixLocus_index J pulled (coefficientRecordedFamily f decl X)
    (coefficientRecordedFamily f decl Y) b
  have rhs := recordedMatrixLocus_index J decl X Y a
  refine lhs.symm.trans (Eq.trans ?_ rhs)
  exact removeIdentities eqn (coefficientRecordedAtIndex J f decl X).property
    (coefficientRecordedAtIndex J f decl Y).property

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
