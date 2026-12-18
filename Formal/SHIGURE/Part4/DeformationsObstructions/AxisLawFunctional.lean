import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawPrincipal
import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveDual
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Reading the dual of a conormal line in Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open Algebra Conormal
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
  (P : Extension.{u} B A) (M : Type u) [AddCommGroup M] [Module A M]

/-- Evaluation on the basis vector detects every functional. -/
def readLine (e : A ≃ₗ[A] P.Cotangent) : (P.Cotangent →ₗ[A] M) ≃ₗ[A] M where
  toFun f := f (e 1)
  invFun m := (LinearMap.toSpanSingleton A M m).comp e.symm.toLinearMap
  left_inv f := by
    ext x
    change e.symm x • f (e 1) = f x
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  right_inv m := by
    change e.symm (e 1) • m = m
    rw [e.symm_apply_apply,one_smul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- All functionals are determined by evaluation at this one input. -/
theorem readLine_apply (e : A ≃ₗ[A] P.Cotangent) (f : P.Cotangent →ₗ[A] M) :
    readLine P M e f = f (e 1) := rfl

/-- When the dual differential is zero the entire line survives. -/
def survivor (e : A ≃ₗ[A] P.Cotangent) (h : dual P M = 0) :
    Obstruction P M ≃ₗ[A] M :=
  (Submodule.quotEquivOfEqBot _ (LinearMap.range_eq_bot.mpr h)).trans (readLine P M e)

end SHIGURE.AxisLaw
