import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricPowerLift

/-! # Functorial maps of the actual symmetric tensor powers -/

universe u v w z
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommSemiring R] {ι : Type u}
  {M : Type v} [AddCommMonoid M] [Module R M]
  {N : Type w} [AddCommMonoid N] [Module R N]
  {P : Type z} [AddCommMonoid P] [Module R P]

/-- A linear map induces a map of permutation quotients. -/
def symPowerMap (f : M →ₗ[R] N) : SymmetricPower R ι M →ₗ[R] SymmetricPower R ι N :=
  symPowerLift ((SymmetricPower.tprod R).compLinearMap (fun _ : ι => f))
    (fun e x => SymmetricPower.tprod_equiv e (fun i => f (x i)))

/-- Every tensor factor retains the original linear map. -/
@[simp] theorem symPowerMap_tprod (f : M →ₗ[R] N) (x : ι → M) :
    symPowerMap f (SymmetricPower.tprod R x) =
      SymmetricPower.tprod R (fun i => f (x i)) :=
  symPowerLift_tprod _ _ x

/-- The identity linear map acts identically on the whole quotient. -/
@[simp] theorem symPowerMap_id :
    symPowerMap (ι := ι) (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply symPowerLinearMap_ext
  intro x
  exact symPowerMap_tprod _ x

/-- Composition is preserved before and after the permutation quotient. -/
theorem symPowerMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    symPowerMap (ι := ι) (g.comp f) = (symPowerMap g).comp (symPowerMap f) := by
  apply symPowerLinearMap_ext
  intro x
  simp only [symPowerMap_tprod, LinearMap.comp_apply]

/-- An actual module equivalence induces an actual symmetric-power equivalence. -/
def symPowerCongr (e : M ≃ₗ[R] N) : SymmetricPower R ι M ≃ₗ[R] SymmetricPower R ι N :=
  LinearEquiv.ofLinear (symPowerMap e.toLinearMap) (symPowerMap e.symm.toLinearMap)
    (by
      apply symPowerLinearMap_ext
      intro x
      simp only [LinearMap.comp_apply, symPowerMap_tprod, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.id_apply])
    (by
      apply symPowerLinearMap_ext
      intro x
      simp only [LinearMap.comp_apply, symPowerMap_tprod, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, LinearMap.id_apply])

end SHIGURE.PolynomialRealizations
