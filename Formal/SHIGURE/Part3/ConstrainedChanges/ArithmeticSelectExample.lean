import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramSelectWords
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedExample

/-! # Law selection retains both isomorphic but differently indexed diagrams

## Implementation notes

Take the entire family of names in Theorem 8.6. The two objects from
the original mixed example are isomorphic. Testing equality after reading
both endpoints and their arrow detects any choice of a common isomorphic
representative in place of one of these objects.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLawExample.Selection

open CategoryTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedMixedFixture PolynomialIndexedMixedIndex PolynomialIndexedMixedNativeExample
  DiagramLaws

attribute [local instance] twoIndices original

/-- Use the prescribed scalar Law at each vertex and translation index. -/
abbrev family := fun i => (tests 2 i).compile

/-- Keep the entire Law family, so even this identity case tests the index. -/
abbrev keep : ∀ i v, Set ((tests 2 i).Name v) := fun _ _ => Set.univ

/-- The selected Law family at each index of the mixed example. -/
abbrev kept := fun i => (tests 2 i).select (keep i)

/-- Presentation on which the selected words are evaluated. -/
abbrev target := fun i => (kept i).compile

local notation "T" => index (tests 2) originalIndex
local notation "U" => index kept originalIndex

/-- The original indexed matrix comparisons before selecting Law names. -/
def sourceMatrices : Groupoid (IndexedDiagramCandidate family ℤ) :=
  indexedCandidateGroupoid (R := ℤ) family shape (fun _ => rfl) T

/-- The selected matrix groupoid over the same translation indices. -/
def targetMatrices : Groupoid (IndexedDiagramCandidate target ℤ) :=
  indexedCandidateGroupoid (R := ℤ) target shape (fun _ => rfl) U

/-- Independent semantic comparisons at the original two indices. -/
def sourceSemantics : Groupoid (IndexedSemanticDiagram family (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) family shape (fun _ => rfl) T

/-- Independent semantic comparisons after keeping all names. -/
def targetSemantics : Groupoid (IndexedSemanticDiagram target (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) target shape (fun _ => rfl) U

attribute [local instance] sourceMatrices targetMatrices sourceSemantics targetSemantics

/-- Quote the actual native diagram at its given Boolean index. -/
abbrev wordAt (i : Bool) :=
  indexedDiagramSyntaxObject family ℤ
    (indexedSemanticCandidate (R := ℤ) family ⟨i, (tests 2 i).pack (diagram i) (two_holds i)⟩)

/-- Read the entire original data from a syntax word before selection. -/
abbrev sourceRead :=
  indexedDiagramEvaluation (R := ℤ) family shape (fun _ => rfl) T ⋙
    allData (R := ℤ) (tests 2) originalIndex

/-- The chosen word evaluates to the whole diagram at the specified index. -/
theorem read_at (i : Bool) : sourceRead.obj (wordAt i) = (withTests i).obj := by
  exact congrArg (allData (R := ℤ) (tests 2) originalIndex).obj
    (indexedDiagramSyntaxObject_toCandidate (R := ℤ) family shape (fun _ => rfl) T
      ⟨i, (tests 2 i).pack (diagram i) (two_holds i)⟩)

/-- Theorem 8.6 on the false-to-true comparison. Both original endpoints
and the complete comparison are recovered by equality after selection. -/
theorem mixed_selected :
    let F := selectWords (R := ℤ) (tests 2) originalIndex keep ⋙
      indexedDiagramEvaluation (R := ℤ) target shape (fun _ => rfl) U ⋙
        allData (R := ℤ) kept originalIndex
    F.obj (wordAt false) = (withTests false).obj ∧
    F.obj (wordAt true) = (withTests true).obj ∧
    ∃ f : wordAt false ⟶ wordAt true, HEq (F.map f) mixed.hom := by
  intro F
  have h : F = sourceRead := by
    change (selectWords (R := ℤ) (tests 2) originalIndex keep ⋙
      indexedDiagramEvaluation (R := ℤ) target shape (fun _ => rfl) U) ⋙
        allData (R := ℤ) kept originalIndex = _
    rw [← selectWords_exact]
    rfl
  rw [h]
  have ff : sourceRead.FullyFaithful :=
    (indexedDiagramEvaluationFullyFaithful (R := ℤ) family shape (fun _ => rfl) T).comp
      (allDataFullyFaithful (R := ℤ) (tests 2) originalIndex)
  refine ⟨read_at false, read_at true, ff.preimage
    (eqToHom (read_at false) ≫ mixed.hom ≫ eqToHom (read_at true).symm), ?_⟩
  rw [Functor.FullyFaithful.map_preimage]
  exact (conj_eqToHom_iff_heq _ _ (read_at false) (read_at true)).1 rfl

end SHIGURE.ConstrainedChanges.DiagramLawExample.Selection
