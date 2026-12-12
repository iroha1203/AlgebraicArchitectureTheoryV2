import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateReadMarkedFunctor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Restriction to the prescribed independent objects

## Implementation notes

Theorem 8.6 uses the whole marked comparison groupoid on the chosen
presentations before passing to local matrix descriptions of arrows.
Here a family of objects reaching the specified full subcategory up
to marked isomorphism suffices for that intermediate equivalence.
-/

universe u w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    {O : I → Type w}
    (F : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})

/-- Use the original lawful objects of Definition 8.5 in the target. -/
private abbrev original (i : I) (A : {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations}) := A

local notation "G" => independentMarkedGroupoid J (original (P := P) (T := T))
local notation "H" => independentMarkedGroupoid J F

/-- For Theorem 8.6, lift the object comparison through the extra
conditions of Definition 8.5, retaining the same whole marked arrows. -/
theorem readMarkedLift_isEquivalence
    (gate : @ObjectProperty (Σ i, {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations})
    (G).toCategory.toCategoryStruct)
    (valid : letI := H
      letI := G
      ∀ X, gate ((readMarkedFunctor J F).obj X))
    (reaches : letI := H
      letI := G
      ∀ Y, gate Y → ∃ X, Nonempty ((readMarkedFunctor J F).obj X ≅ Y)) :
    letI := H
    letI := G
    (gate.lift (readMarkedFunctor J F) valid).IsEquivalence := by
  letI := H
  letI := G
  let R := readMarkedFunctor J F
  letI : R.Full := (readMarkedFullyFaithful J F).full
  letI : R.Faithful := (readMarkedFullyFaithful J F).faithful
  letI : (gate.lift R valid).EssSurj := by
    constructor
    intro Y
    obtain ⟨X, ⟨c⟩⟩ := reaches Y.obj Y.property
    exact ⟨X, ⟨ObjectProperty.isoMk _ c⟩⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
