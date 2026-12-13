import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricBaseChangeTensors
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreePieces

/-! # Arbitrary scalar extension of the actual symmetric quotient

Both arrows are descended from multilinear maps on the original tensor
generators. The inverse multiplies the scalar factors. The construction
also covers degree zero and the zero ring.
-/

universe u v
noncomputable section
open scoped TensorProduct

namespace SHIGURE.PolynomialRealizations

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {M : Type v} [AddCommGroup M] [Module R M]

/-- Restrict the extended symmetric degree along the algebra map to receive the original tensor
generators in Proposition 7.9(4). -/
local instance extendedSymmetricModule (n : ℕ) : Module R (SymmetricDegree S (S ⊗[R] M) n) :=
  Module.compHom _ (algebraMap R S)

/-- The induced scalar tower permits linear extension from the original symmetric quotient over any
algebra in Proposition 7.9(4). -/
local instance extendedSymmetricTower (n : ℕ) :
    IsScalarTower R S (SymmetricDegree S (S ⊗[R] M) n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- Scalar tensors of original symmetric generators determine a linear map. -/
theorem symDegreeScalarTensor_ext {N : Type*} [AddCommGroup N]
    [Module R N] [Module S N] [IsScalarTower R S N] (n : ℕ)
    {f g : S ⊗[R] SymmetricDegree R M n →ₗ[S] N}
    (h : ∀ (s : S) (x : ULift.{u} (Fin n) → M),
      f (s ⊗ₜ[R] SymmetricPower.tprod R x) = g (s ⊗ₜ[R] SymmetricPower.tprod R x)) :
    f = g := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s q
  have hs : (f.restrictScalars R).comp (TensorProduct.mk R S (SymmetricDegree R M n) s) =
      (g.restrictScalars R).comp (TensorProduct.mk R S (SymmetricDegree R M n) s) := by
    apply symPowerLinearMap_ext
    exact h s
  exact LinearMap.congr_fun hs q

/-- Send every original tensor factor to its unit scalar extension. -/
def symDegreeScalarMap (n : ℕ) :
    SymmetricDegree R M n →ₗ[R] SymmetricDegree S (S ⊗[R] M) n :=
  symPowerLift
    (((SymmetricPower.tprod S).restrictScalars R).compLinearMap
      (fun _ : ULift.{u} (Fin n) => TensorProduct.mk R S M 1))
    (fun e x => SymmetricPower.tprod_equiv e (fun i => (1 : S) ⊗ₜ[R] x i))

/-- B.4 scalar extension on the original symmetric quotient. This normal form maps a pure
tensor to its scalar-extended generators.
-/
@[simp] theorem symDegreeScalarMap_tprod (n : ℕ) (x : ULift.{u} (Fin n) → M) :
    symDegreeScalarMap (S := S) n (SymmetricPower.tprod R x) =
      SymmetricPower.tprod S (fun i => (1 : S) ⊗ₜ[R] x i) :=
  symPowerLift_tprod _ _ x

/-- The canonical scalar-extension arrow on symmetric degree quotients. -/
def symDegreeBaseChangeForward (n : ℕ) :
    S ⊗[R] SymmetricDegree R M n →ₗ[S] SymmetricDegree S (S ⊗[R] M) n :=
  (symDegreeScalarMap n).liftBaseChange S

/-- The forward B.4 comparison on tensor generators. This normal form keeps the external
scalar as a scalar multiple of the extended pure tensor.
-/
@[simp] theorem symDegreeBaseChangeForward_tmul_tprod (n : ℕ) (s : S)
    (x : ULift.{u} (Fin n) → M) :
    symDegreeBaseChangeForward n (s ⊗ₜ[R] SymmetricPower.tprod R x) =
      s • SymmetricPower.tprod S (fun i => (1 : S) ⊗ₜ[R] x i) := by
  rw [symDegreeBaseChangeForward, LinearMap.liftBaseChange_tmul, symDegreeScalarMap_tprod]

/-- Multilinear return map, extended slot by slot from the original quotient. -/
def symDegreeBaseChangeReturnMultilinear (n : ℕ) :
    MultilinearMap S (fun _ : ULift.{u} (Fin n) => S ⊗[R] M)
      (S ⊗[R] SymmetricDegree R M n) :=
  scalarExtendMultilinear n
    ((TensorProduct.mk R S (SymmetricDegree R M n) 1).compMultilinearMap
      (SymmetricPower.tprod R))

/-- The inverse construction on generators with unit scalars. It identifies the original
tensor inside scalar extension and supports the first round trip.
-/
@[simp] theorem symDegreeBaseChangeReturnMultilinear_one (n : ℕ)
    (x : ULift.{u} (Fin n) → M) :
    symDegreeBaseChangeReturnMultilinear n (fun i => (1 : S) ⊗ₜ[R] x i) =
      (1 : S) ⊗ₜ[R] SymmetricPower.tprod R x :=
  scalarExtendMultilinear_one _ _ x

/-- Permutation invariance of the inverse multilinear construction. It supplies descent to
the actual symmetric quotient over an arbitrary commutative base.
-/
theorem symDegreeBaseChangeReturnMultilinear_perm (n : ℕ)
    (e : Equiv.Perm (ULift.{u} (Fin n))) (x : ULift.{u} (Fin n) → S ⊗[R] M) :
    symDegreeBaseChangeReturnMultilinear n (x ∘ e) =
      symDegreeBaseChangeReturnMultilinear n x := by
  have he : (symDegreeBaseChangeReturnMultilinear (R := R) (S := S) (M := M) n).domDomCongr e =
      symDegreeBaseChangeReturnMultilinear n := by
    apply scalarTensorMultilinear_ext
    intro y
    change symDegreeBaseChangeReturnMultilinear n (fun i => (1 : S) ⊗ₜ[R] y (e i)) = _
    rw [symDegreeBaseChangeReturnMultilinear_one, symDegreeBaseChangeReturnMultilinear_one]
    exact congrArg (fun q => (1 : S) ⊗ₜ[R] q) (SymmetricPower.tprod_equiv e y)
  exact MultilinearMap.congr_fun he x

/-- Descend the return map through the actual permutation quotient. -/
def symDegreeBaseChangeBackward (n : ℕ) :
    SymmetricDegree S (S ⊗[R] M) n →ₗ[S] S ⊗[R] SymmetricDegree R M n :=
  symPowerLift (symDegreeBaseChangeReturnMultilinear n)
    (symDegreeBaseChangeReturnMultilinear_perm n)

/-- The inverse B.4 comparison on unit-scaled pure generators. This computation is the
generating case of the base-change round trip.
-/
@[simp] theorem symDegreeBaseChangeBackward_tprod_one (n : ℕ)
    (x : ULift.{u} (Fin n) → M) :
    symDegreeBaseChangeBackward n (SymmetricPower.tprod S (fun i => (1 : S) ⊗ₜ[R] x i)) =
      (1 : S) ⊗ₜ[R] SymmetricPower.tprod R x := by
  rw [symDegreeBaseChangeBackward, symPowerLift_tprod,
    symDegreeBaseChangeReturnMultilinear_one]

/-- The return arrow multiplies every scalar coefficient in the tuple. -/
theorem symDegreeBaseChangeBackward_tprod_tmul (n : ℕ)
    (s : ULift.{u} (Fin n) → S) (x : ULift.{u} (Fin n) → M) :
    symDegreeBaseChangeBackward n (SymmetricPower.tprod S (fun i => s i ⊗ₜ[R] x i)) =
      (∏ i, s i) ⊗ₜ[R] SymmetricPower.tprod R x := by
  rw [symDegreeBaseChangeBackward, symPowerLift_tprod]
  change scalarExtendMultilinear n _ (fun i => s i ⊗ₜ[R] x i) = _
  rw [scalarExtendMultilinear_tmul]
  simp only [LinearMap.compMultilinearMap_apply, TensorProduct.mk_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The inverse after the forward B.4 comparison fixes every scalar tensor. The proof uses
tensor and symmetric generation for arbitrary modules.
-/
theorem symDegreeBaseChangeBackward_forward (n : ℕ) :
    (symDegreeBaseChangeBackward (R := R) (S := S) (M := M) n).comp
      (symDegreeBaseChangeForward n) = LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s q
  have h :
      (((symDegreeBaseChangeBackward (R := R) (S := S) (M := M) n).comp
          (symDegreeBaseChangeForward n)).restrictScalars R).comp
          (TensorProduct.mk R S (SymmetricDegree R M n) s) =
        TensorProduct.mk R S (SymmetricDegree R M n) s := by
    apply symPowerLinearMap_ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      TensorProduct.mk_apply, symDegreeBaseChangeForward_tmul_tprod, map_smul,
      symDegreeBaseChangeBackward_tprod_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact LinearMap.congr_fun h q

/-- The forward after the inverse B.4 comparison fixes every extended symmetric tensor.
This is the second round trip for arbitrary scalar extension.
-/
theorem symDegreeBaseChangeForward_backward (n : ℕ) :
    (symDegreeBaseChangeForward (R := R) (S := S) (M := M) n).comp
      (symDegreeBaseChangeBackward n) = LinearMap.id := by
  have h :
      ((symDegreeBaseChangeForward (R := R) (S := S) (M := M) n).comp
        (symDegreeBaseChangeBackward n)).compMultilinearMap (SymmetricPower.tprod S) =
        SymmetricPower.tprod S := by
    apply scalarTensorMultilinear_ext (R := R) (S := S) (M := M)
      (N := SymmetricDegree S (S ⊗[R] M) n) n
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      symDegreeBaseChangeBackward_tprod_one, symDegreeBaseChangeForward_tmul_tprod, one_smul]
  apply symPowerLinearMap_ext
  intro x
  exact MultilinearMap.congr_fun h x

/-- Symmetric powers commute with arbitrary coefficient extension. -/
def symDegreeBaseChangeEquiv (n : ℕ) :
    S ⊗[R] SymmetricDegree R M n ≃ₗ[S] SymmetricDegree S (S ⊗[R] M) n :=
  LinearEquiv.ofLinear (symDegreeBaseChangeForward n) (symDegreeBaseChangeBackward n)
    (symDegreeBaseChangeForward_backward n) (symDegreeBaseChangeBackward_forward n)

/-- The canonical B.4 equivalence retains the forward generator formula. Its normal form
is the externally scaled tuple of extended original generators.
-/
@[simp] theorem symDegreeBaseChangeEquiv_tmul_tprod (n : ℕ) (s : S)
    (x : ULift.{u} (Fin n) → M) :
    symDegreeBaseChangeEquiv n (s ⊗ₜ[R] SymmetricPower.tprod R x) =
      s • SymmetricPower.tprod S (fun i => (1 : S) ⊗ₜ[R] x i) :=
  symDegreeBaseChangeForward_tmul_tprod n s x

/-- The inverse canonical B.4 equivalence collects the scalars of all pure factors. This
normal form computes scalar descent on symmetric generators.
-/
@[simp] theorem symDegreeBaseChangeEquiv_symm_tprod_tmul (n : ℕ)
    (s : ULift.{u} (Fin n) → S) (x : ULift.{u} (Fin n) → M) :
    (symDegreeBaseChangeEquiv n).symm (SymmetricPower.tprod S (fun i => s i ⊗ₜ[R] x i)) =
      (∏ i, s i) ⊗ₜ[R] SymmetricPower.tprod R x :=
  symDegreeBaseChangeBackward_tprod_tmul n s x

end SHIGURE.PolynomialRealizations
