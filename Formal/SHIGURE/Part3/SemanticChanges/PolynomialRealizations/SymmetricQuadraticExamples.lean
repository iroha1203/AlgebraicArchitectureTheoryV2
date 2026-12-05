import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.RankOneSymmetricPower
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveBasicExamples

/-! # Symmetric tensors evaluated in the original nonlinear model

The actual degree-two tensor supplies the coefficient of the model's
quadratic quantity. Its all-algebra value and coefficient reduction agree
with the independently defined Part I model; degree one still fails.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R]

/-- Read a rank-one tensor as the coefficient of a specified monomial. -/
def rankOneSymmetricMonomial {σ : Type u} (s : σ) (n : ℕ)
    (c : SymmetricPower R (ULift.{u} (Fin n)) R) : MvPolynomial σ R :=
  C (rankOneSymPowerEquiv R (ULift.{u} (Fin n)) c) * X s ^ n

/-- Every algebra evaluates the tensor coefficient and the monomial together. -/
theorem rankOneSymmetricMonomial_aeval {σ : Type u} (s : σ) (n : ℕ)
    (c : SymmetricPower R (ULift.{u} (Fin n)) R) (S : Type u) [CommRing S] [Algebra R S]
    (x : σ → S) :
    aeval x (rankOneSymmetricMonomial s n c) =
      algebraMap R S (rankOneSymPowerEquiv R (ULift.{u} (Fin n)) c) * x s ^ n := by
  simp only [rankOneSymmetricMonomial, map_mul, map_pow, aeval_C, aeval_X]

namespace SymmetricQuadraticExamples

open ActualModelExamples

/-- The degree-two coefficient is an actual pure symmetric tensor over integers. -/
def squareTensor : SymmetricPower ℤ (ULift (Fin 2)) ℤ :=
  SymmetricPower.tprod ℤ (fun _ => 1)

/-- The canonical rank-one readout of the actual tensor is one. -/
@[simp] theorem squareTensor_readout :
    rankOneSymPowerEquiv ℤ (ULift (Fin 2)) squareTensor = 1 := by
  rw [squareTensor, rankOneSymPowerEquiv_tprod, Finset.prod_const_one]

/-- The tensor's polynomial equals the independent actual quantity polynomial. -/
theorem quantity_polynomial :
    rankOneSymmetricMonomial (R := ℤ)
      (⟨⟨SortName.state, .here⟩, 0⟩ :
        InputCoordinate (sig := signature) (fun _ => 1) [SortName.state])
      2 squareTensor = natural.coefficients.quantity () 0 := by
  change C (rankOneSymPowerEquiv ℤ (ULift (Fin 2)) squareTensor) * X _ ^ 2 = X _ ^ 2
  rw [squareTensor_readout, C_1, one_mul]

/-- All algebra points recover the quantity in the original Lawful model. -/
theorem quantity_actual_model (S : Type) [CommRing S] [Algebra ℤ S] (x : S) :
    aeval (fun _ => x)
      (rankOneSymmetricMonomial (R := ℤ) (Unit.unit) 2 squareTensor) =
    ((model.evaluate S).obj.quantity ()
      (Assignment.cons (fun _ => x) Assignment.empty)) 0 := by
  rw [rankOneSymmetricMonomial_aeval, squareTensor_readout, map_one, one_mul]
  rfl

/-- The tensor polynomial also recovers the independent all-algebra natural map. -/
theorem quantity_natural_map :
    evaluate (fun _ : ULift (Fin 1) =>
      rankOneSymmetricMonomial (R := ℤ)
        (⟨⟨SortName.state, .here⟩, 0⟩ :
          InputCoordinate (sig := signature) (fun _ => 1) [SortName.state])
        2 squareTensor) = natural.quantity () := by
  apply NaturalMap.ext
  intro S inst alg
  funext x j
  change aeval x (rankOneSymmetricMonomial _ 2 squareTensor) = _
  rw [rankOneSymmetricMonomial_aeval, squareTensor_readout, map_one, one_mul]
  rfl

/-- Arbitrary coefficient transport of the tensor polynomial uses the same coefficients. -/
theorem quantity_polynomial_map {S : Type} [CommRing S] (f : ℤ →+* S) :
    MvPolynomial.map f
      (rankOneSymmetricMonomial (R := ℤ) Unit.unit 2 squareTensor) =
      (X Unit.unit : MvPolynomial Unit S) ^ 2 := by
  simp only [rankOneSymmetricMonomial, squareTensor_readout, C_1, one_mul,
    map_pow, MvPolynomial.map_X]

/-- Integer reduction reaches the original actual coefficient-change arrow. -/
theorem quantity_reduction_mod_two (x : ℤ) :
    ActualModelExamples.reductionModTwo.hom.onSort .state
      (fun _ => aeval (fun _ : Unit => x)
        (rankOneSymmetricMonomial Unit.unit 2 squareTensor)) 0 =
      ((model.evaluate (ZMod 2)).obj.quantity ()
        (Assignment.cons (fun _ => algebraMap ℤ (ZMod 2) x) Assignment.empty)) 0 := by
  rw [rankOneSymmetricMonomial_aeval, squareTensor_readout, map_one, one_mul]
  change algebraMap ℤ (ZMod 2) (x ^ 2) = (algebraMap ℤ (ZMod 2) x) ^ 2
  exact map_pow _ _ _

/-- The symmetric square does not acquire a linear degree chart. -/
theorem square_not_linear :
    ¬ natural.HasDegreeBounds BoundedPrimitiveBasicExamples.linearBounds :=
  BoundedPrimitiveBasicExamples.natural_not_hasLinearBounds

end SymmetricQuadraticExamples
end SHIGURE.PolynomialRealizations
