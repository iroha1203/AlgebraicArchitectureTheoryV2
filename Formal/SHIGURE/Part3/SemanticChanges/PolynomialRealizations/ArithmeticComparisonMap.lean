import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticReindex
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticAction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingNaturality

/-! # Coefficient maps on all comparisons of arithmetic changes -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  {J₀ J₁ : Type u} (L₀ : J₀ → ArithmeticEquation R sig₀) (L₁ : J₁ → ArithmeticEquation R sig₁)

variable {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
  [Algebra R S] [Algebra R S'] [Algebra R S'']

/-- The full native comparison groupoid at the indicated algebra. -/
abbrev ArithmeticBased (S : Type u) [CommRing S] [Algebra R S] :=
  InducedCategory _ (arithmeticBasedObject E₀ E₁ d₀ d₁ D L₀ L₁ S)

/-- The full groupoid of basis labels at the indicated algebra. -/
abbrev ArithmeticAction (S : Type u) [CommRing S] [Algebra R S] :=
  InducedCategory _ (arithmeticActionObject E₀ E₁ d₀ d₁ D L₀ L₁ S)

/-- The original semantic map and the comparison map use the same prescribed-data equality. -/
def arithmeticComparisonMap (g : S →ₐ[R] S') :
    ArithmeticBased E₀ E₁ d₀ d₁ D L₀ L₁ S ⥤ ArithmeticBased E₀ E₁ d₀ d₁ D L₀ L₁ S' where
  obj p := ArithmeticMovingPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁ p g
  map f := InducedCategory.homMk
    (NaturalLinearComparison.reindex (MovingFixedData.baseChange_algebraMap E₀ E₁ D g)
      (NaturalLinearComparison.baseChange f.hom g.toRingHom))
  map_id p := by
    apply InducedCategory.hom_ext
    exact (congrArg (NaturalLinearComparison.reindex
      (MovingFixedData.baseChange_algebraMap E₀ E₁ D g))
      (NaturalLinearComparison.baseChange_refl _ g.toRingHom)).trans
      (NaturalLinearComparison.reindex_refl _)
  map_comp f h := by
    apply InducedCategory.hom_ext
    exact (congrArg (NaturalLinearComparison.reindex
      (MovingFixedData.baseChange_algebraMap E₀ E₁ D g))
      (NaturalLinearComparison.baseChange_trans f.hom h.hom g.toRingHom)).trans
      (NaturalLinearComparison.reindex_trans _ _ _)

end SHIGURE.PolynomialRealizations
