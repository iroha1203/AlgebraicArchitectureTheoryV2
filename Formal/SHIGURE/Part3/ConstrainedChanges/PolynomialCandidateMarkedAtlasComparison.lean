import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePreservesExtraTests

/-! # Comparison invariance on the independently fixed diagrams

## Implementation notes

The hypothesis in Definition 8.5 is local. It compares the
equations and unit conditions over one common affine test.
The conclusion concerns independent covers and all translations.
Realizability is required only for the fixed coordinates.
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

variable (invariance : PreservesExtraTests J decl)

include invariance

/-- Theorem 8.6. A whole marked comparison transports the
atlas condition when both original diagrams realize their
prescribed sections. Their chosen covers can be unrelated. -/
theorem markedAtlasLocus_compare :
    letI := G
    ∀ {X Y : Obj}, (X ⟶ Y) →
      X.2.val.FixedAtlas (decl X.1) → Y.2.val.FixedAtlas (decl Y.1) →
      (markedAtlasLocus J decl X ↔ markedAtlasLocus J decl Y) := by
  letI := G
  intro X Y m a b
  exact ⟨fun h => X.2.val.compareAdmission Y.2.val _ _ (invariance m) h b,
    fun h => Y.2.val.compareAdmission X.2.val _ _ (invariance (inv m)) h a⟩

/-- Theorem 8.6. Without additional scalar prescriptions, the
comparison result holds on the whole original groupoid. Shared
sorts and all the original named geometric marks are retained. -/
theorem markedAtlasLocus_compare_empty (empty : ∀ i, (decl i).labels = ∅) :
    letI := G
    ∀ {X Y : Obj}, (X ⟶ Y) → (markedAtlasLocus J decl X ↔ markedAtlasLocus J decl Y) := by
  letI := G
  intro X Y m
  exact markedAtlasLocus_compare J decl invariance m
    (X.2.val.fixedAtlasOfEmpty _ (empty X.1)) (Y.2.val.fixedAtlasOfEmpty _ (empty Y.1))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
