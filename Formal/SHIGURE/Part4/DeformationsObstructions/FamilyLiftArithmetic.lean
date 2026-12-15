import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingNaturality
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftMoving

/-!
# The full polynomial Laws in Proposition 7.9 and Theorem 12.2

## Implementation notes

The residuals from the term equations alone do not impose polynomial
Laws involving addition and scalar multiplication. Retain both families
of arithmetic equations in the chart. Forgetting these tests below
is compatible with evaluation, without asserting the converse.
-/

noncomputable section
namespace SHIGURE.FamilyLift
open PolynomialRealizations

universe u
variable {k R B C : Type u} [CommRing k] [CommRing R] [CommRing B] [CommRing C]
  [Algebra k R] [Algebra k B] [Algebra k C]
  {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData k i m n K ρ)
  {J₀ J₁ : Type u} [Finite J₀] [Finite J₁]
  (L₀ : J₀ → ArithmeticEquation k sig₀) (L₁ : J₁ → ArithmeticEquation k sig₁)
  (π : B →ₐ[k] R) (y : ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ R)

/-- Both endpoints satisfy their arithmetic Laws on every test algebra. -/
abbrev Changes :=
  Solutions (fun x => ArithmeticMovingPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁ x π) y

/-- Scheme lifts correspond to changes with the specified reduction and
with the two full families of polynomial Laws of Definition 6.1. -/
def arithmeticLifts :
    Points π (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁) y ≃
      Changes E₀ E₁ d₀ d₁ D L₀ L₁ π y :=
  FamilyLift.compare π (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁)
    (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁)
    (fun x => ArithmeticMovingPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁ x π)
    (fun q => arithmeticMovingEquiv_natural E₀ E₁ d₀ d₁ D L₀ L₁ q π) y

/-- Each change maps to the original change after scalar extension.
The Laws remain imposed on the extended models. -/
theorem arithmeticNatural (π' : C →ₐ[k] R) (g : B →ₐ[k] C) (hg : π'.comp g = π)
    (f : Points π (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁) y) :
    (arithmeticLifts E₀ E₁ d₀ d₁ D L₀ L₁ π' y
        (mapPoint π π' g hg (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁) y f)).val =
      ArithmeticMovingPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁
        (arithmeticLifts E₀ E₁ d₀ d₁ D L₀ L₁ π y f).val g :=
  arithmeticMovingEquiv_natural E₀ E₁ d₀ d₁ D L₀ L₁ f.val g

/-- Restricting the quotient point along the extra Law quotient recovers
the same underlying models and matrix of the lifted change. -/
theorem arithmeticUnderlying
    (f : Points π (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁) y) :
    (arithmeticLifts E₀ E₁ d₀ d₁ D L₀ L₁ π y f).val.val =
      movingPointEquiv E₀ E₁ d₀ d₁ D
        (f.val.comp (Ideal.Quotient.mkₐ k (movingArithmeticIdeal E₀ E₁ d₀ d₁ D L₀ L₁))) :=
  arithmeticMovingEquiv_val E₀ E₁ d₀ d₁ D L₀ L₁ f.val

/-- The specified class tests a simultaneous lift with all original Laws. -/
theorem arithmeticZero (hp : Function.Surjective π) (h : RingHom.ker π ^ 2 = ⊥) :
    obstruction π (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁) y hp = 0 ↔
      Nonempty (Changes E₀ E₁ d₀ d₁ D L₀ L₁ π y) :=
  zero_iff π (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁)
    (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁)
    (fun x => ArithmeticMovingPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁ x π)
    (fun q => arithmeticMovingEquiv_natural E₀ E₁ d₀ d₁ D L₀ L₁ q π) y hp h

end SHIGURE.FamilyLift
