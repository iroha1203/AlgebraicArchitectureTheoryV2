import Mathlib.CategoryTheory.HomCongr
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedExecution

/-! # Whole marked Hom transport over the original translation arrow

## Implementation notes

The comparison step of Theorem 8.6 uses the full Hom of the independent
marked groupoid. Mathlib's Hom congruence conjugates both endpoints.
The bookkeeping here shows that it preserves every translation fiber.
-/

universe u w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))} {O : I → Type w}
    (J : OriginalDiagramIndex P S same)
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})
    {i j : I} {X X' : O i} {Y Y' : O j}

local notation "G" => independentMarkedGroupoid J read

/-- The inverse comparison in Theorem 8.6 stays over the same identity
when the given marked isomorphism leaves the translation unchanged. -/
theorem markedInverse_index :
    letI := G
    ∀ (a : (⟨i, X⟩ : Σ l, O l) ≅ (⟨i, X'⟩ : Σ l, O l)), a.hom.val.index = 𝟙 i → a.inv.val.index = 𝟙 i := by
  letI := G
  intro a ha
  have e := congrArg (fun f : (⟨i, X'⟩ : Σ l, O l) ⟶ (⟨i, X'⟩ : Σ l, O l) => f.val.index) a.inv_hom_id
  change a.inv.val.index ≫ a.hom.val.index = 𝟙 i at e
  rw [ha, Category.comp_id] at e
  exact e

/-- This transport lemma for Theorem 8.6 permits different frames at
the endpoints and keeps the full arrow of the index of Definition 8.5. -/
theorem markedHomCongr_index :
    letI := G
    ∀ (a : (⟨i, X⟩ : Σ l, O l) ≅ (⟨i, X'⟩ : Σ l, O l)) (b : (⟨j, Y⟩ : Σ l, O l) ≅ (⟨j, Y'⟩ : Σ l, O l)),
      a.hom.val.index = 𝟙 i → b.hom.val.index = 𝟙 j →
      ∀ f : (⟨i, X⟩ : Σ l, O l) ⟶ (⟨j, Y⟩ : Σ l, O l), (Iso.homCongr a b f).val.index = f.val.index := by
  letI := G
  intro a b ha hb f
  change a.inv.val.index ≫ f.val.index ≫ b.hom.val.index = f.val.index
  rw [markedInverse_index J read a ha, hb, Category.comp_id, Category.id_comp]

/-- For Theorem 8.6 package the inverse Hom transport with its index
equation, using only the identity indices of the two given counits. -/
def markedHomTransport :
    letI := G
    {a : (⟨i, X⟩ : Σ l, O l) ≅ (⟨i, X'⟩ : Σ l, O l) // a.hom.val.index = 𝟙 i} →
    {b : (⟨j, Y⟩ : Σ l, O l) ≅ (⟨j, Y'⟩ : Σ l, O l) // b.hom.val.index = 𝟙 j} →
    {e : ((⟨i, X'⟩ : Σ l, O l) ⟶ (⟨j, Y'⟩ : Σ l, O l)) ≃ ((⟨i, X⟩ : Σ l, O l) ⟶ (⟨j, Y⟩ : Σ l, O l)) //
      ∀ f, (e f).val.index = f.val.index} := by
  letI := G
  intro a b
  exact ⟨Iso.homCongr a.val.symm b.val.symm, markedHomCongr_index J read a.val.symm b.val.symm
    (markedInverse_index J read a.val a.property) (markedInverse_index J read b.val b.property)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
