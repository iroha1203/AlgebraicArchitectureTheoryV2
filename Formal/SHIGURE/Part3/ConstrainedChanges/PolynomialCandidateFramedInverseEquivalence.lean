import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecoverInverseFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixEvaluation

/-! # Evaluation with all descended inverse entries

## Implementation notes

Compose the two equivalences with the specified direction of
recovery. Reading the result forgets no part of the original
comparison and gives exactly the unadorned evaluation.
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

variable (stable : ∀ i (A : IndependentMarkedDiagram (P i) T), A.OriginalRelations →
    A.admitsMarkedAtlas (decl i) → A.OriginalAllowedExtrasInvariant (decl i))
local notation "E" => inverseFamilyEquivalence J decl stable
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => framedNormalForm J decl

/-- Theorem 8.6. The generated local expressions present
the independent diagrams with the complete inverse family. -/
def framedInverseEquivalence :
    letI := H
    FramedSyntax J decl ≌ (Σ i, WithInverses decl i) := by
  letI := G
  letI := H
  exact (framedSyntaxEquivalence J decl).trans (recoverInverseEquivalence J decl stable)

/-- Theorem 8.6. The composite on every object and arrow is the
original evaluation, with only the extra records forgotten. -/
theorem framedInverseEquivalence_read :
    letI := G
    letI := H
    (framedInverseEquivalence J decl stable).functor ⋙ (E).functor =
      (framedSyntaxEquivalence J decl).functor := by
  letI := G
  letI := H
  change (framedSyntaxEquivalence J decl).functor ⋙
    (recoverInverseFunctor J decl stable ⋙ (E).functor) = _
  rw [recoverInverseFunctor_read]
  rfl

/-- Theorem 8.6. Evaluation with the descended inverse family
keeps the translation of the complete matrix normal form. -/
theorem framedInverseEquivalence_index {x y : FramedSyntax J decl} (f : x ⟶ y) :
    letI := H
    letI := M
    ((framedInverseEquivalence J decl stable).functor.map f).val.index =
      ((N).map f).1 := by
  letI := H
  letI := M
  exact recordedMatrixLocus_index J decl ((N).obj x) ((N).obj y) ((N).map f)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
