import Formal.SHIGURE.Part4.Ariadne.ObserveFailureRead

/-! # Two independently prescribed section values on the punctured line -/

noncomputable section
namespace SHIGURE.Ariadne.Observation.Line
open CategoryTheory TopCat TopologicalSpace Opposite
universe u
variable (k : Type u)

/-- A negative point of the open. -/
def minus : punctured := ⟨(-1 : ℝ),neg_ne_zero.mpr one_ne_zero⟩

/-- A positive point of the open. -/
def plus : punctured := ⟨(1 : ℝ),one_ne_zero⟩

/-- The section equal to the first value on the negative half-line
and the second on the positive half-line. -/
def split (a : k × k) : LocallyConstant punctured k where
  toFun x := if (x.val : ℝ) < 0 then a.1 else a.2
  isLocallyConstant := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have h : (x.val : ℝ) ≠ 0 := x.property
    rcases lt_or_gt_of_ne h with hx | hx
    · have o : IsOpen {y : punctured | (y.val : ℝ) < 0} :=
        isOpen_lt continuous_subtype_val continuous_const
      exact (o.eventually_mem hx).mono fun y hy =>
        (if_pos (show (y.val : ℝ) < 0 from hy)).trans (if_pos hx).symm
    · have o : IsOpen {y : punctured | (0 : ℝ) < y.val} :=
        isOpen_lt continuous_const continuous_subtype_val
      exact (o.eventually_mem hx).mono fun y hy =>
        (if_neg (not_lt.mpr (show (0 : ℝ) < y.val from hy).le)).trans (if_neg hx.not_gt).symm

/-- Each section is recovered from its two sample values. -/
def pairs : LocallyConstant punctured k ≃ k × k where
  toFun f := (f minus,f plus)
  invFun := split k
  left_inv f := by
    ext x
    have h : (x.val : ℝ) ≠ 0 := x.property
    change (if (x.val : ℝ) < 0 then f minus else f plus) = f x
    rcases lt_or_gt_of_ne h with hx | hx
    · rw [if_pos hx]
      exact on_interval k (I := Set.Iio 0) (fun _ t => ne_of_lt t) isPreconnected_Iio
        f minus x (show (-1 : ℝ) < 0 from neg_lt_zero.mpr one_pos) hx
    · rw [if_neg hx.not_gt]
      exact on_interval k (I := Set.Ioi 0) (fun _ t => ne_of_gt t) isPreconnected_Ioi
        f plus x (show (0 : ℝ) < 1 from one_pos) hx
  right_inv a := by
    change ((if (-1 : ℝ) < 0 then a.1 else a.2),if (1 : ℝ) < 0 then a.1 else a.2) = a
    rw [if_pos (neg_lt_zero.mpr one_pos),if_neg (not_lt.mpr zero_le_one)]

end SHIGURE.Ariadne.Observation.Line
