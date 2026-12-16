import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveComparison
import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverPolynomial

/-! # Bounded polynomial realizations at all declaration indices of Theorem 10.6

Each declaration patch retains its own signature, ranks, degrees
and equations. All use the same coefficient morphism.
-/

noncomputable section
namespace SHIGURE.PolyCover
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open CoeffPairs.Nerve Transition.Family
universe w u v u' v' a b
variable {I : Type w} {σ : I → Signature.{u}} [∀ i, IsEmpty (σ i).Rel]
  [∀ i, IsEmpty (σ i).Partial] {J : I → Type u}
  (E : ∀ i, J i → ActualPolynomialEquation (σ i)) (rank : ∀ i, (σ i).SortType → ℕ)
  (d : ∀ i, SheafPolynomialDegreeBounds (σ i)) {X : Scheme.{u}} (U : FppfCover.{u,v} X)
  {R : Type u} [CommRing R] {K : I → Type u} (c : R →+* Γ(X, ⊤))
  (L : ∀ i, K i → ArithmeticEquation R (σ i))

/-- Restrict all bounded polynomial models with their arithmetic Laws. -/
def coefficientFamily :=
  chart (fun i => source (models (E i) (rank i) (d i)) U.f)
    (fun i => target (models (E i) (rank i) (d i)) U.f)
    (fun i => nerve (E i) (rank i) (d i) U c (L i))
    (fun i => nerveComparison (E i) (rank i) (d i) U c (L i))

/-- Simultaneous effectivity for all the polynomial models and linear maps. -/
theorem coefficientFamily_equiv : (coefficientFamily E rank d U c L).IsEquivalence :=
  chart_isEquivalence _ _ _ _ (fun i => nerveEquiv (E i) (rank i) (d i) U c (L i))

end SHIGURE.PolyCover
