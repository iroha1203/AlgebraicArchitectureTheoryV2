import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingPoints

/-! # Scalar restriction of the arithmetic moving chart

The semantic map acts directly on the two models and their change. The
classification of points is used only in the naturality theorem.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  {J₀ J₁ : Type u} (L₀ : J₀ → ArithmeticEquation R sig₀) (L₁ : J₁ → ArithmeticEquation R sig₁)

variable {S S' : Type u} [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']

/-- Restrict an independent change along the test map, preserving both families of Laws. -/
def ArithmeticMovingPoint.mapTestAlgebra
    (p : ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ S) (g : S →ₐ[R] S') :
    ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ S' := by
  refine ⟨p.val.mapTestAlgebra E₀ E₁ d₀ d₁ D g, ?_⟩
  rw [MovingTestSemanticPoint.SatisfiesLaws, MovingTestSemanticPoint.mapTestAlgebra_source_val,
    MovingTestSemanticPoint.mapTestAlgebra_target_val]
  have hc : g.toRingHom.comp (algebraMap R S) = algebraMap R S' := g.comp_algebraMap
  constructor
  · intro j
    have h := p.val.source.val.satisfiesLaw_baseChange (algebraMap R S) g.toRingHom
      (L₀ j).2.2 (p.property.1 j)
    rw [hc] at h
    exact h
  · intro j
    have h := p.val.target.val.satisfiesLaw_baseChange (algebraMap R S) g.toRingHom
      (L₁ j).2.2 (p.property.2 j)
    rw [hc] at h
    exact h

/-- The underlying semantic map agrees with restriction of the whole original change. -/
theorem ArithmeticMovingPoint.mapTestAlgebra_val
    (p : ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ S) (g : S →ₐ[R] S') :
    (p.mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁ g).val =
      p.val.mapTestAlgebra E₀ E₁ d₀ d₁ D g := rfl

variable [Finite J₀] [Finite J₁]

/-- Proposition 7.9(1,4) on test algebras, with no flatness restriction. -/
theorem arithmeticMovingEquiv_natural
    (q : ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁ →ₐ[R] S) (g : S →ₐ[R] S') :
    arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁ (g.comp q) =
      (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁ q).mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁ g := by
  apply Subtype.ext
  rw [ArithmeticMovingPoint.mapTestAlgebra_val, arithmeticMovingEquiv_val,
    arithmeticMovingEquiv_val, ← movingPointEquiv_natural]
  rfl

end SHIGURE.PolynomialRealizations
