import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricPowerLift

/-! # All degrees of the actual rank-one symmetric tensor power

Multiplication gives a linear equivalence from the symmetric power of the
coefficient ring to the ring itself. The empty power and the zero ring use
the same construction.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

variable (R : Type u) [CommSemiring R] (ι : Type u) [Fintype ι]

/-- Multiplication descends to the actual permutation quotient. -/
def rankOneSymPowerProduct : SymmetricPower R ι R →ₗ[R] R :=
  symPowerLift (MultilinearMap.mkPiAlgebra R ι R) fun e x => Equiv.prod_comp e x

/-- The product reads every pure tensor, for every finite index type. -/
@[simp] theorem rankOneSymPowerProduct_tprod (x : ι → R) :
    rankOneSymPowerProduct R ι (SymmetricPower.tprod R x) = ∏ i, x i :=
  symPowerLift_tprod _ _ x

/-- The unit pure tensor generates the entire rank-one symmetric power. -/
theorem rankOneSymPower_tprod (x : ι → R) :
    SymmetricPower.tprod R x =
      (∏ i, x i) • SymmetricPower.tprod R (fun _ : ι => (1 : R)) := by
  simpa only [smul_eq_mul, mul_one] using
    (SymmetricPower.tprod R (ι := ι) (M := R)).map_smul_univ x (fun _ => 1)

/-- Insert a scalar as a multiple of the unit pure tensor. -/
def rankOneSymPowerUnit : R →ₗ[R] SymmetricPower R ι R where
  toFun r := r • SymmetricPower.tprod R (fun _ : ι => (1 : R))
  map_add' r s := add_smul r s _
  map_smul' r s := mul_smul r s _

/-- Multiplication and insertion recover all scalars, including degree zero. -/
theorem rankOneSymPower_product_unit :
    (rankOneSymPowerProduct R ι).comp (rankOneSymPowerUnit R ι) = LinearMap.id := by
  apply LinearMap.ext
  intro r
  change rankOneSymPowerProduct R ι
    (r • SymmetricPower.tprod R (fun _ : ι => (1 : R))) = r
  rw [map_smul, rankOneSymPowerProduct_tprod, Finset.prod_const_one, smul_eq_mul, mul_one]

/-- Insertion after multiplication recovers every element of the quotient. -/
theorem rankOneSymPower_unit_product :
    (rankOneSymPowerUnit R ι).comp (rankOneSymPowerProduct R ι) = LinearMap.id := by
  apply symPowerLinearMap_ext
  intro x
  change (rankOneSymPowerProduct R ι (SymmetricPower.tprod R x)) •
    SymmetricPower.tprod R (fun _ : ι => (1 : R)) = SymmetricPower.tprod R x
  rw [rankOneSymPowerProduct_tprod]
  exact (rankOneSymPower_tprod R ι x).symm

/-- The actual rank-one symmetric power is canonically the coefficient ring. -/
def rankOneSymPowerEquiv : SymmetricPower R ι R ≃ₗ[R] R :=
  LinearEquiv.ofLinear (rankOneSymPowerProduct R ι) (rankOneSymPowerUnit R ι)
    (rankOneSymPower_product_unit R ι) (rankOneSymPower_unit_product R ι)

/-- The equivalence evaluates arbitrary pure tensors by multiplication. -/
@[simp] theorem rankOneSymPowerEquiv_tprod (x : ι → R) :
    rankOneSymPowerEquiv R ι (SymmetricPower.tprod R x) = ∏ i, x i :=
  rankOneSymPowerProduct_tprod R ι x

/-- The inverse retains the actual unit symmetric tensor. -/
@[simp] theorem rankOneSymPowerEquiv_symm (r : R) :
    (rankOneSymPowerEquiv R ι).symm r =
      r • SymmetricPower.tprod R (fun _ : ι => (1 : R)) := rfl

end SHIGURE.PolynomialRealizations
