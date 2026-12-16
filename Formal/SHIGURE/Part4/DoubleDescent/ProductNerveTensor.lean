import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveComparison
import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverTensor

/-! # Tensor realizations at all declaration indices of Theorem 10.6

The expanded signature and clauses depend on the declaration index.
The coefficient cover and base ring map are common to the family.
-/

noncomputable section
namespace SHIGURE.DomainLaws
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
open CoeffPairs.Nerve Transition.Family
universe w u v u' v' a b
variable {k : Type u} [CommRing k] {I : Type w} {σ : I → Signature.{u}} {J : I → Type a}
  (P : ∀ i, AffineLawPresentation k (expanded (σ i))) (L : ∀ i, J i → Clause (σ i))
  {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) (U : FppfCover.{u,v} X)

/-- Simultaneous comparison retaining the auxiliary sorts and inclusion equations. -/
def coefficientFamily :=
  chart (fun i => source (TensorCover.models (expanded (σ i))) U.f)
    (fun i => target (TensorCover.models (expanded (σ i))) U.f)
    (fun i => nerve (P i) (L i) b U)
    (fun i => nerveComparison (P i) (L i) b U)

/-- Recover the objects and all maps of these tensor families. -/
theorem coefficientFamily_equiv : (coefficientFamily P L b U).IsEquivalence :=
  chart_isEquivalence _ _ _ _ (fun i => nerveEquiv (P i) (L i) b U)

end SHIGURE.DomainLaws
