import Mathlib.Tactic.Ring
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicFree

/-! # Injectivity of the relation map in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z


variable (R : Type u) [CommRing R]

/-- Reading the first coordinate of a relation. -/
theorem first (x : F R) : b R x 0 = x 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single n c => simp [b,e,Finsupp.single_apply]

/-- Only the preceding coordinate also contributes at a successor. -/
theorem next (x : F R) (n : ℕ) : b R x (n+1) = x (n+1) - 2 * x n := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,Finsupp.add_apply,hx,hy,mul_add]
    exact sub_add_sub_comm _ _ _ _
  | single i c =>
    simp only [b,e,Finsupp.lift_apply,Finsupp.sum_single_index,zero_smul,
      Finsupp.smul_apply,Finsupp.sub_apply,Finsupp.single_apply,Nat.succ.injEq,smul_eq_mul]
    split_ifs <;> ring

/-- The recurrence kills all coefficients of any element in the kernel. -/
theorem injective : Function.Injective (b R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  ext n
  induction n with
  | zero => rw [← first R x,h]
  | succ n ih =>
    have k := next R x n
    rw [h,ih,Finsupp.zero_apply,Finsupp.zero_apply,mul_zero,sub_zero] at k
    exact k.symm

end SHIGURE.Dyadic
