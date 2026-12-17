import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceOverlap
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! # The quotient of overlap values in (13.5)

## Implementation notes

Use the additive range of the inclusion, since local changes act
by addition. An ideal quotient would kill the unit as well. The
classification on the two opens is applied in SequenceIndependent.
-/

noncomputable section
namespace SHIGURE.Alternating


/-- Only differences coming from the first open can change the initial value. -/
abbrev changes : AddSubgroup (away 6) := fromTwo.toAddMonoidHom.range

/-- The concrete additive quotient of the two principal localizations. -/
abbrev Quot := (away 6) ⧸ changes

/-- Project the initial coordinate to the quotient. -/
def project : away 6 →+ Quot := QuotientAddGroup.mk' changes

/-- The class specified by the chosen pair of local solutions. -/
def marked : Quot := project (difference.val 0)

/-- Vanishing means that the value can be supplied on the first open. -/
theorem project_zero (x : away 6) : project x = 0 ↔ ∃ y, fromTwo y = x :=
  QuotientAddGroup.eq_zero_iff x

/-- No power of two can cancel the factor three in the denominator. -/
theorem not_dyadic : (-1 / 3 : ℚ) ∉ away 2 := by
  intro h
  obtain ⟨a,n,ha⟩ := (clear 2 _).mp h
  rw [div_mul_eq_mul_div,div_eq_iff (by norm_num : (3 : ℚ) ≠ 0)] at ha
  have he : (-1 : ℤ) * 2^n = a * 3 := by exact_mod_cast ha
  have hc : IsCoprime (3 : ℤ) 2 := ⟨1,-1,by decide⟩
  have hd : (3 : ℤ) ∣ -1 * 2^n := he.symm ▸ dvd_mul_left 3 a
  exact (by decide : ¬ (3 : ℤ) ∣ -1) (hc.pow_right.dvd_of_dvd_mul_right hd)

/-- The actual initial coordinate is nonzero even after quotienting. -/
theorem nonzero : marked ≠ 0 := by
  intro h
  obtain ⟨x,hx⟩ := (project_zero _).mp h
  have e : x.val = -1 / 3 := (congrArg Subtype.val hx).trans value
  exact not_dyadic (e ▸ x.property)

end SHIGURE.Alternating
