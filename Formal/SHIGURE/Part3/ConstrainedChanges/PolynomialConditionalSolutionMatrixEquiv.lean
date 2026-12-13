import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineConsumer

/-! # All matrix comparisons in the original evaluated fiber

## Implementation notes

Use the original native comparison condition before converting
each comparison into its full invertible matrix family.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))

open PolynomialIndexedMatrixComparisons

local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "fixed" => fixedAtTest (S := S) a
local notation "F" => FinitePolynomialConditional.endpoint (R := S) P Q same T edge side
local notation "sol" => FinitePolynomialConditional.Solutions (R := S) P Q same T edge side fixed

/-- Corollary 8.9. An arbitrary observation leaves exactly the
whole matrix families satisfying the fixed-endpoint triangle. -/
def solutionMatrixEquiv {Z : Type*} :
    letI := G
    ∀ (ev : EndpointFiber F fixed ⥤ Discrete Z) (V : Set Z)
      (x y : sol ev V), (x ⟶ y) ≃
      {M : OriginalMatrixComparison (S := S) P Q same T x.fst.fst y.fst.fst //
        (F).map M.toNative ≫ y.fst.iso.hom = x.fst.iso.hom} := by
  letI := G
  intro ev V x y
  let e := nativeMatrixEquiv (S := S) P Q same T x.fst.fst y.fst.fst
  exact (FinitePolynomialConditional.comparisonEquiv (R := S) P Q same T edge side fixed ev V x y).trans
    (e.subtypeEquiv (fun γ => by
      have h := e.symm_apply_apply γ
      change MatrixComparison.toNative (e γ) = γ at h
      rw [h]))

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
