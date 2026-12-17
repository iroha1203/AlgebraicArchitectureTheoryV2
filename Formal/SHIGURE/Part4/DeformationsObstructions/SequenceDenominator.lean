import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceAway

/-! # Changing denominators on the principal cover of Spec ℤ -/

noncomputable section
namespace SHIGURE.Alternating


/-- A power clears the denominator of every local element. -/
theorem clear (d : ℤ) [NeZero d] (x : ℚ) :
    x ∈ away d ↔ ∃ a : ℤ, ∃ n : ℕ, x * (d : ℚ)^n = (a : ℚ) := by
  have h : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (NeZero.ne d)
  rw [mem_away]
  exact exists_congr fun _ => exists_congr fun _ => eq_div_iff (pow_ne_zero _ h)

/-- If d divides e, every allowed denominator for d is allowed for e. -/
theorem inclusion {d e : ℤ} [NeZero d] [NeZero e] (h : d ∣ e) :
    away d ≤ away e := by
  intro x hx
  obtain ⟨a,n,ha⟩ := (clear d x).mp hx
  obtain ⟨b,hb⟩ := h
  refine (clear e x).mpr ⟨a*b^n,n,?_⟩
  rw [hb,Int.cast_mul,mul_pow,← mul_assoc,ha,Int.cast_mul,Int.cast_pow]

/-- The restriction sends the very same rational number to the overlap. -/
def cut {d e : ℤ} [NeZero d] [NeZero e] (h : d ∣ e) : away d →+* away e :=
  (Subalgebra.inclusion (inclusion h)).toRingHom

/-- Restriction leaves the rational value unchanged. -/
theorem cut_val {d e : ℤ} [NeZero d] [NeZero e] (h : d ∣ e) (x : away d) :
    (cut h x).val = x.val := rfl

end SHIGURE.Alternating
