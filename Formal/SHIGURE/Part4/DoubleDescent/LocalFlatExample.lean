import Formal.SHIGURE.Part4.DoubleDescent.LocalFlatData
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod

/-! # Reduction modulo two in Definition 10.7 -/

noncomputable section
namespace SHIGURE.LocalFlat.Example
open TensorRealization TensorProduct
universe u

/-- Multiplication by two is injective over the integers. Its actual
scalar extension to the two-element field kills the nonzero unit tensor. -/
theorem twice :
    let f := (2 : ℕ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
    Function.Injective f ∧ ¬ Function.Injective (f.baseChange (ZMod 2)) := by
  intro f
  constructor
  · intro x y h
    change (2 : ℕ) • x = (2 : ℕ) • y at h
    simpa only [two_smul, ← two_mul, mul_right_inj' (show (2 : ℤ) ≠ 0 by decide)] using h
  · let e := extendScalarSort (k := ℤ) (ZMod 2)
    let v := (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)
    intro i
    have a : f.baseChange (ZMod 2) v = 0 := by
      apply e.injective
      rw [map_zero]
      change extendScalarSort (ZMod 2) (f.baseChange (ZMod 2) ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ))) = 0
      rw [LinearMap.baseChange_tmul, extendScalarSort_tmul]
      decide
    have h := congrArg e (i (a.trans (map_zero _).symm))
    unfold v e at h
    rw [extendScalarSort_tmul, one_smul, map_zero] at h
    exact one_ne_zero h

/-- For the same coefficient change, the split inclusion of the first
summand retains the chosen projection as left inverse. -/
theorem split_mod_two :
    ((LinearMap.fst ℤ ℤ ℤ).baseChange (ZMod 2)).comp
      ((LinearMap.inl ℤ ℤ ℤ).baseChange (ZMod 2)) = LinearMap.id ∧
      Function.Injective ((LinearMap.inl ℤ ℤ ℤ).baseChange (ZMod 2)) :=
  split (ZMod 2) _ _ (LinearMap.fst_comp_inl ℤ ℤ ℤ)

end SHIGURE.LocalFlat.Example
