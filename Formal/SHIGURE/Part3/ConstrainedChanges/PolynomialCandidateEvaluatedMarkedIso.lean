import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRegluedComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalArrayComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalArrayLocus

/-! # The actual array evaluation in the original marked groupoid

## Implementation notes

For Theorem 8.6, compare the diagram obtained by evaluating the
extracted matrices to the original object, retaining the identity
translation arrow. Equality of two objects within a single index
does not require any equality of translation arrows.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same) (i : I) (A : IndependentMarkedDiagram (P i) T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- Read the independent objects of Definition 8.5 without choosing a candidate. -/
private abbrev read (j : I) (a : {B : IndependentMarkedDiagram (P j) T // B.OriginalRelations}) := a

/-- The independently given lawful object in Definition 8.5. -/
private abbrev orig : Σ j, {B : IndependentMarkedDiagram (P j) T // B.OriginalRelations} := ⟨i, A, law⟩
/-- Use the actual evaluation of the extracted arrays in Theorem 8.6. -/
private abbrev evaluated : Σ j, {B : IndependentMarkedDiagram (P j) T // B.OriginalRelations} :=
  ⟨i, A.evaluateOriginalArrays law U tests, A.evaluateOriginalArrays_relations law U tests⟩

local notation "G" => independentMarkedGroupoid J (read (T := T) (P := P))

omit [Groupoid I] in
/-- For Theorem 8.6 the original overlap laws identify the two lawful objects. -/
private theorem agreement :
    (⟨A.evaluateOriginalArrays law U tests, A.evaluateOriginalArrays_relations law U tests⟩ :
      {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations}) =
    ⟨A.regluedDiagram law U tests, A.regluedDiagram_relations law U tests⟩ :=
  Subtype.ext (A.evaluateOriginalArrays_eq law U tests)

/-- Transport the comparison of Theorem 8.6 inside one fiber using equality of lawful objects. -/
private def atIndex (X : {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations})
    (eq : X = ⟨A.regluedDiagram law U tests, A.regluedDiagram_relations law U tests⟩) :
    letI := G
    {c : (⟨i, X⟩ : Σ j, {B : IndependentMarkedDiagram (P j) T // B.OriginalRelations}) ≅ orig i A law //
      c.hom.val.index = 𝟙 i} := by
  letI := G
  subst X
  exact ⟨regluedMarkedIso J i A law U tests, rfl⟩

/-- This object comparison in Theorem 8.6 uses the extracted arrays
and the original chart frames. It preserves the translation index of
Definition 8.5 without requiring the index groupoid to be trivial. -/
def evaluatedMarkedIso :
    letI := G
    {c : evaluated i A law U tests ≅ orig i A law // c.hom.val.index = 𝟙 i} :=
  atIndex J i A law U tests _ (agreement i A law U tests)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
