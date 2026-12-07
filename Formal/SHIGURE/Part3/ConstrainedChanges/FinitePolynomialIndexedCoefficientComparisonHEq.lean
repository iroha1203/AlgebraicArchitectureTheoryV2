import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedComparisonHEq
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedCoefficientVertexHEq

/-! # Coefficient laws on every original native indexed arrow -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams PolynomialIndexedNativeComparisons

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- Successive coefficient changes keep the original index arrow and
agree with the direct change at every original vertex. -/
theorem coefficientComparison_comp_heq (b : R →ₐ[k] S) (c : S →ₐ[k] U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (γ : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E) :
    HEq (comparison P Q same T c (comparison P Q same T b γ))
      (comparison P Q same T (c.comp b) γ) := by
  refine Comparison.hext (object_comp P b c D) (object_comp P b c E) ?_ ?_
  · rfl
  · exact coefficientVertex_comp_heq P Q same T b c γ

/-- Changing along the identity keeps the original index arrow and
every original vertex map. -/
theorem coefficientComparison_id_heq
    {D E : IndexedSemanticDiagram P (R := U)}
    (γ : Comparison T.theory.toTheoryIndex (T.nativeData (R := U)) D E) :
    HEq (comparison P Q same T (AlgHom.id k U) γ) γ := by
  refine Comparison.hext (object_id P D) (object_id P E) ?_ ?_
  · rfl
  · exact coefficientVertex_id_heq P Q same T γ

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
