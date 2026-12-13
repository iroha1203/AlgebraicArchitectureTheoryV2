import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMoving

/-! # The quotient classifies changes satisfying the two polynomial Law families -/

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

/-- Independent semantic changes which satisfy the indicated Chapter 6 Laws. -/
abbrev ArithmeticMovingPoint (S : Type u) [CommRing S] [Algebra R S] :=
  {p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D //
    p.SatisfiesLaws E₀ E₁ d₀ d₁ D L₀ L₁}

variable [Finite J₀] [Finite J₁]

/-- First impose the original change equations and then the two arithmetic Law families. -/
abbrev ArithmeticMovingRing :=
  MovingCoordinateRing E₀ E₁ d₀ d₁ D ⧸ movingArithmeticIdeal E₀ E₁ d₀ d₁ D L₀ L₁

variable {S : Type u} [CommRing S] [Algebra R S]

/-- The algebra point equivalence retains the original endpoint data and full linear change. -/
def arithmeticMovingEquiv :
    (ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁ →ₐ[R] S) ≃
      ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ S :=
  (quotientAlgebraPointEquiv (movingArithmeticIdeal E₀ E₁ d₀ d₁ D L₀ L₁) S).trans
    (Equiv.subtypeEquiv (movingPointEquiv E₀ E₁ d₀ d₁ D)
      (movingArithmeticIdeal_le_ker_iff E₀ E₁ d₀ d₁ D L₀ L₁))

/-- Forgetting the new Laws precomposes the classifying ring map with the quotient. -/
theorem arithmeticMovingEquiv_val
    (q : ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁ →ₐ[R] S) :
    (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁ q).val =
      movingPointEquiv E₀ E₁ d₀ d₁ D
        (q.comp (Ideal.Quotient.mkₐ R (movingArithmeticIdeal E₀ E₁ d₀ d₁ D L₀ L₁))) := rfl

end SHIGURE.PolynomialRealizations
