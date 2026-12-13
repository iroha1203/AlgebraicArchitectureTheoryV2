import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticMarkedFull

/-! # The intrinsic arithmetic locus of Theorem 8.6

## Implementation notes

The original atlas condition tests the original prescriptions and units.
Impose Definition 6.1 directly on the sheaf objects. Defining this locus
by existence of coefficient records would assume the desired completeness.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)
  (d : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "D" => fun i => labels (L i) (d i)
local notation "G" => independentMarkedGroupoid J (fun i (x : {A : IndependentMarkedDiagram (P i) T // IndependentMarkedDiagram.OriginalRelations A}) => x)
local notation "H" => independentMarkedGroupoid (index L J) (fun i (x : {A : IndependentMarkedDiagram (compile (L i)) T // IndependentMarkedDiagram.OriginalRelations A}) => x)

/-- The independent object test includes both the old admissibility
condition and all arithmetic Laws on the original carriers. -/
def sheafLocus :
    @ObjectProperty (Σ i, {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations})
      (G).toCategory.toCategoryStruct :=
  fun X => X.2.val.admitsMarkedAtlas (d X.1) ∧ (L X.1).SheafHolds X.2.val

/-- Compiled admission and the two independent tests agree on each
object, before taking any quotient by comparison. -/
theorem markedLocus_iff :
    letI := G
    letI := H
    ∀ X, markedAtlasLocus (index L J) D X ↔
      sheafLocus L J d ((readMarked (T := T) L J).obj X) := by
  letI := G
  letI := H
  rintro ⟨i, A, h⟩
  exact (L i).admits_iff ((L i).unmark A) (d i)

/-- All original marked diagrams can be read at their own translation
index. The path actions and original named relations are unchanged. -/
theorem readMarked_surjective :
    letI := G
    letI := H
    Function.Surjective (readMarked (T := T) L J).obj := by
  letI := G
  letI := H
  rintro ⟨i, A, h⟩
  exact ⟨⟨i, (L i).mark A, h⟩, rfl⟩

end SHIGURE.ConstrainedChanges.DiagramLaws
