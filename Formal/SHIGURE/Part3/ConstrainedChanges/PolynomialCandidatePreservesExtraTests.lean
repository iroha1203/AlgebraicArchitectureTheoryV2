import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompareAdmission
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientLocus

/-! # The local comparison hypothesis on the original tests

## Implementation notes

Use the two actual frames over one and the same affine test.
The input concerns only the written equations and unit
conditions. Global admission and inverse records are outputs.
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
local notation "Obj" => (Σ i, IndependentLawfulObjects (P := P) T i)

/-- Definition 8.5. Every original marked comparison, including
changes of translation, preserves the local extra conditions on
frames realizing the specified fixed coordinates. -/
def PreservesExtraTests : Prop :=
    letI := independentLawfulGroupoid J T
    ∀ {X Y : Σ i, IndependentLawfulObjects (P := P) T i}, (X ⟶ Y) →
      ∀ (R : Type u) [CommRing R] (q : Spec (.of R) ⟶ T.left)
        (a : X.2.val.OriginalAffineTest q) (b : Y.2.val.OriginalAffineTest q),
        OriginalAffineTest.Allowed X.2.val a (decl X.1) →
        OriginalAffineTest.Allowed Y.2.val b (decl Y.1) →
        OriginalAffineTest.ExtraConditions X.2.val a →
        OriginalAffineTest.ExtraConditions Y.2.val b

/-- The identity comparison in Definition 8.5 recovers the
invariance used in the descent of one lawful diagram. -/
theorem PreservesExtraTests.reframe (h : PreservesExtraTests J decl)
    (i : I) (A : IndependentMarkedDiagram (P i) T) (law : A.OriginalRelations) :
    A.OriginalAllowedExtrasInvariant (decl i) := by
  letI := G
  let X : Obj := ⟨i, A, law⟩
  intro R inst q a b ha hb
  exact ⟨h (𝟙 X) R q a b ha hb, h (𝟙 X) R q b a hb ha⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
