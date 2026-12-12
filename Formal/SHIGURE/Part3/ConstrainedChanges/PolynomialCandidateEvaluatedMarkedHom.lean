import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedHomCongruence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEvaluatedMarkedIso

/-! # All marked comparisons between two evaluated extractions

## Implementation notes

The two objects may be trivialized on unrelated affine covers. Apply
the actual marked counit twice, so that the original translation arrow
is never discarded. This concerns the Hom of the evaluated objects,
prior to reading its matrix representation.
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

variable (j : I) (B : IndependentMarkedDiagram (P j) T)
    (lb : B.OriginalRelations) (V : Scheme.AffineOpenCover.{u,u} T.left)
    (tt : ∀ r, B.OriginalAffineTest (V.f r))

/-- The Hom comparison in Theorem 8.6 transports every original marked
arrow to the evaluations, using only the two original chart families. -/
def evaluatedMarkedHomEquiv :
    letI := G
    {e : (orig i A law ⟶ orig j B lb) ≃
      (evaluated i A law U tests ⟶ evaluated j B lb V tt) //
      ∀ f, (e f).val.index = f.val.index} :=
  markedHomTransport J (read (P := P) (T := T))
    (evaluatedMarkedIso J i A law U tests) (evaluatedMarkedIso J j B lb V tt)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
