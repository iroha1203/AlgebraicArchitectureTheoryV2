import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedCoefficientFunctorUnit

/-! # Coefficient composition on the original indexed comparison functors -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- The actual indexed coefficient maps compose on all original
comparisons, with their original native vertices and fixed marks. -/
theorem indexedSemanticCoefficientFunctor_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    indexedSemanticCoefficientFunctor P Q same T b ⋙ indexedSemanticCoefficientFunctor P Q same T c =
      indexedSemanticCoefficientFunctor P Q same T (c.comp b) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := U) P Q same T
  exact Functor.hext (object_comp P b c)
    (fun _ _ γ => coefficientComparison_comp_heq P Q same T b c γ)

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
