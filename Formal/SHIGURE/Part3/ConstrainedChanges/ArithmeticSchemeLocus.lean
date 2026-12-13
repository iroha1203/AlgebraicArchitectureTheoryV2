import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeMatrixRead
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSolutionMatrixEquiv

/-! # Original matrix comparisons with an independent object test

## Implementation notes

Use the actual comparison on the independent endpoint, so that the
matrix triangle is stated directly in the original vocabulary.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine
  FinitePolynomialConditionalAffine PolynomialIndexedMatrixComparisons

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "F" => FinitePolynomialConditional.endpoint (R := S) P Q same T edge side

/-- The Hom bijection of Corollary 8.9 on the independent locus
specified by the original arithmetic tests, for any discrete evaluation. -/
def locusMatrices {Z : Type*} (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics S))) :
    letI := G
    ∀ (B : ObjectProperty (IndexedSemanticDiagram P (R := S)))
      (ev : EndpointFiber (B.ι ⋙ F) a ⥤ Discrete Z) (V : Set Z)
      (x y : EvaluatedFiber ev V), (x ⟶ y) ≃
      {M : OriginalMatrixComparison (S := S) P Q same T x.fst.fst.obj y.fst.fst.obj //
        (F).map M.toNative ≫ y.fst.iso.hom = x.fst.iso.hom} := by
  letI := G
  intro B ev V x y
  let e := nativeMatrixEquiv (S := S) P Q same T x.fst.fst.obj y.fst.fst.obj
  refine (evaluatedHomEquiv ev V x y).symm.trans
    ((originalTriangle B F a x.fst y.fst).trans ?_)
  exact e.subtypeEquiv (fun γ => by
    have h := e.symm_apply_apply γ
    change MatrixComparison.toNative (e γ) = γ at h
    rw [h])

end SHIGURE.ConstrainedChanges.DiagramLaws
