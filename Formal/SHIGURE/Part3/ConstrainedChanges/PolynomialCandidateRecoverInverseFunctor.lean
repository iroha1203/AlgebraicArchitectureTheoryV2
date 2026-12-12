import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseFamilyEquivalence

/-! # The original translation action on the recovered records

## Implementation notes

Reconstruct each destination family on the independent object.
Carry the full original arrow, even for translations with the
same action on names. Composition uses the original product.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)


local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentMarkedGroupoid J (readWithInverses decl)
local notation "L" => ObjectProperty.FullSubcategory (markedAtlasLocus J decl)

variable (stable : ∀ i (A : IndependentMarkedDiagram (P i) T), A.OriginalRelations →
    A.admitsMarkedAtlas (decl i) → A.OriginalAllowedExtrasInvariant (decl i))
local notation "E" => inverseFamilyEquivalence J decl stable

/-- Theorem 8.6. Install the unique family and transport it along
every original marked comparison, with its original translation. -/
def recoverInverseFunctor :
    letI := G
    letI := H
    L ⥤ (Σ i, WithInverses decl i) := by
  letI := G
  letI := H
  exact {
    obj := fun X => ⟨X.obj.1,
      installInverses decl stable X.obj.1 X.obj.2.val X.obj.2.property X.property⟩
    map := fun f => ⟨⟨f.hom.val.index, f.hom.val.whole, f.hom.val.vertex_base⟩, f.hom.property⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- Theorem 8.6. Reconstruction followed by forgetting is the
original functor on objects and whole comparisons. -/
theorem recoverInverseFunctor_read :
    letI := G
    letI := H
    recoverInverseFunctor J decl stable ⋙ (E).functor = 𝟭 L := by
  letI := G
  letI := H
  rfl

/-- Theorem 8.6. The chosen recovery is itself an equivalence. -/
def recoverInverseEquivalence :
    letI := G
    letI := H
    L ≌ (Σ i, WithInverses decl i) := by
  letI := G
  letI := H
  let F := recoverInverseFunctor J decl stable
  letI : (F ⋙ (E).functor).IsEquivalence := by
    rw [show F ⋙ (E).functor = 𝟭 L from recoverInverseFunctor_read J decl stable]
    infer_instance
  letI := Functor.isEquivalence_of_comp_right F (E).functor
  exact F.asEquivalence

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
