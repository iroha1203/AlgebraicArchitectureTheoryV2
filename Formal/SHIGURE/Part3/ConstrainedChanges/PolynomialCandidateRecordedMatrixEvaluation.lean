import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixLocus

/-! # The evaluation functor reads arrays and their translation arrows

## Implementation notes

The two equivalences used in Theorem 8.6 leave the original index
unchanged on objects and use the matrix family's own arrow on Homs.
These computations identify the composite functor before any choices
made for the inverse equivalence.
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

/-- The independent objects of Definition 8.5 before the extra locus. -/
private abbrev native (i : I) (A : {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations}) := A

local notation "G" => independentMarkedGroupoid J (native (P := P) (T := T))

variable (D E : Σ i, RecordedCandidate decl i)

local notation "M" => recordedMatrixGroupoid J decl

/-- The forward map in Theorem 8.6 reads the actual evaluation of
the given array family, carrying its proof of admission separately. -/
theorem recordedMatrixLocus_obj :
    letI := G
    letI := M
    ((recordedMatrixLocusEquivalence J decl).functor.obj D).obj =
      ⟨D.1, D.2.1.evaluate⟩ := by
  letI := G
  letI := M
  rfl

/-- Theorem 8.6 keeps the translation of Definition 8.5 on the final
comparison in the full subcategory, including nonidentity loops. -/
theorem recordedMatrixLocus_index (f : RecordedMatrixHom J decl D E) :
    letI := G
    letI := M
    ((recordedMatrixLocusEquivalence J decl).functor.map (show D ⟶ E from f)).hom.val.index = f.1 :=
  recordedMatrixHomEquiv_index J decl D E f

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
