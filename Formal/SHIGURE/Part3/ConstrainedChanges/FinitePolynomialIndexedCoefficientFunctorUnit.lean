import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedCoefficientComparisonHEq

/-! # Coefficient unit on the original indexed comparison functor -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k U : Type u} [CommRing k] [CommRing U] [Algebra k U]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- The actual indexed coefficient maps fix every original native
comparison along the identity coefficient map. -/
theorem indexedSemanticCoefficientFunctor_id :
    letI := indexedSemanticGroupoid (R := U) P Q same T
    indexedSemanticCoefficientFunctor P Q same T (AlgHom.id k U) =
      𝟭 (IndexedSemanticDiagram P (R := U)) := by
  letI := indexedSemanticGroupoid (R := U) P Q same T
  exact Functor.hext (object_id P) (fun _ _ γ => coefficientComparison_id_heq P Q same T γ)

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
