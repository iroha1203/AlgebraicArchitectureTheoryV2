import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateWithInverses
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSyntaxFamily

/-! # Descent to the original locus with all inverse records

## Implementation notes

Use comparison invariance only on admitted lawful objects.
Forgetting the family is fully faithful on the original marked
comparisons over all translations, and reaches every object
at exactly its original index.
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
local notation "forgetF" => readMarkedFunctor J (readWithInverses decl)

variable (stable : ∀ i (A : IndependentMarkedDiagram (P i) T), A.OriginalRelations →
    A.admitsMarkedAtlas (decl i) → A.OriginalAllowedExtrasInvariant (decl i))

/-- Theorem 8.6. An inverse family over each admitted object,
including its original prescribed sections. -/
def installInverses (i : I) (A : IndependentMarkedDiagram (P i) T)
    (law : A.OriginalRelations) (h : A.admitsMarkedAtlas (decl i)) : WithInverses decl i :=
  ⟨⟨A, law⟩, A.recoveredInverses (decl i) (stable i A law h) h,
    ((A.admitsMarkedAtlas_iff_family (decl i) (stable i A law h)).mp h).1⟩

/-- Theorem 8.6. Forgetting all the inverse variables retains
the original independent locus and all its comparisons. -/
def inverseFamilyEquivalence :
    letI := G
    letI := H
    (Σ i, WithInverses decl i) ≌ (markedAtlasLocus J decl).FullSubcategory := by
  letI := G
  letI := H
  have valid : ∀ X, markedAtlasLocus J decl ((forgetF).obj X) :=
    fun X => readWithInverses_admits decl X.1 X.2
  let F := (markedAtlasLocus J decl).lift forgetF valid
  letI : F.IsEquivalence := by
    apply readMarkedLift_isEquivalence J (readWithInverses decl) (markedAtlasLocus J decl) valid
    rintro ⟨i, A, law⟩ h
    exact ⟨⟨i, installInverses decl stable i A law h⟩, ⟨Iso.refl _⟩⟩
  exact F.asEquivalence

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
