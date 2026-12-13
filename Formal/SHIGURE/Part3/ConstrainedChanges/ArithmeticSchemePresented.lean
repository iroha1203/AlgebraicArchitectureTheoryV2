import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeLocus

/-! # Reading every presented comparison as a matrix family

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

/-- Transfer the triangle on the independent model through a
presentation equivalence, retaining all its Hom sets. -/
def presentedMatrices {Z A : Type*} [Groupoid A]
    (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics S))) :
    letI := G
    ∀ (B : ObjectProperty (IndexedSemanticDiagram P (R := S)))
      (ev : EndpointFiber (B.ι ⋙ F) a ⥤ Discrete Z) (V : Set Z)
      (e : A ≌ EvaluatedFiber ev V) (p r : A), (p ⟶ r) ≃
      {M : OriginalMatrixComparison (S := S) P Q same T
          (e.functor.obj p).fst.fst.obj (e.functor.obj r).fst.fst.obj //
        (F).map M.toNative ≫ (e.functor.obj r).fst.iso.hom = (e.functor.obj p).fst.iso.hom} := by
  letI := G
  intro B ev V e p r
  exact e.fullyFaithfulFunctor.homEquiv.trans
    (locusMatrices T edge side a B ev V (e.functor.obj p) (e.functor.obj r))

end SHIGURE.ConstrainedChanges.DiagramLaws
