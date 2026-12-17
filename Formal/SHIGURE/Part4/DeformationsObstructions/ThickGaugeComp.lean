import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGauge

/-! # Composition of vertex comparisons in Section 12.4

## Implementation notes

The operations on comparisons use the underlying affine equivalences.
Transporting addition through `gauges` would leave its agreement with actual
composition to be checked. Only the coefficient formulas need free vertices.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V)
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)

/-- The identity comparison in Section 12.4 fixes every vertex input. -/
def gaugeId : P.Gauge π :=
  fun _ => ⟨AffineEquiv.refl B _, rfl, fun _ => rfl⟩

/-- Apply `b` first and `d` second. Both preserve the linear part and reduction. -/
def gaugeComp (b d : P.Gauge π) : P.Gauge π := fun i =>
  ⟨(b i).val.trans (d i).val, by
    change (b i).val.linear.trans (d i).val.linear = LinearEquiv.refl B _
    rw [(b i).property.1, (d i).property.1, LinearEquiv.refl_trans],
    fun a => ((d i).property.2 ((b i).val a)).trans ((b i).property.2 a)⟩

/-- Invert each comparison. Its reduction follows by testing the original
reduction condition on the inverse image of each input. -/
def gaugeInv (b : P.Gauge π) : P.Gauge π := fun i =>
  ⟨(b i).val.symm, by
    rw [AffineEquiv.linear_symm, (b i).property.1, LinearEquiv.refl_symm],
    fun a => by
      have h := (b i).property.2 ((b i).val.symm a)
      rw [AffineEquiv.apply_symm_apply] at h
      exact h.symm⟩

/-- The identity satisfies the comparison square for any family of edges. -/
theorem intertwines_id (f : P.Family B) : P.Intertwines π f f (P.gaugeId π) :=
  fun _ _ => rfl

/-- Pasting the squares for `b` and `d` gives the square for `gaugeComp`. -/
theorem intertwines_comp {f g h : P.Family B} {b d : P.Gauge π}
    (hb : P.Intertwines π f g b) (hd : P.Intertwines π g h d) :
    P.Intertwines π f h (P.gaugeComp π b d) := by
  intro e a
  change (d e.2.1).val ((b e.2.1).val ((f e).val a)) =
    (h e).val ((d e.1).val ((b e.1).val a))
  rw [hb e, hd e]

/-- The inverse comparison reverses the square on every edge. -/
theorem intertwines_inv {f g : P.Family B} {b : P.Gauge π}
    (hb : P.Intertwines π f g b) : P.Intertwines π g f (P.gaugeInv π b) := by
  intro e a
  change (b e.2.1).val.symm ((g e).val a) = (f e).val ((b e.1).val.symm a)
  apply (b e.2.1).val.injective
  rw [AffineEquiv.apply_symm_apply, hb e, AffineEquiv.apply_symm_apply]

variable [∀ x, Module.Free k (P.A x)]

/-- The identity comparison corresponds to the zero vertex cochain under `gauges`. -/
theorem gauges_id : P.gauges π (P.gaugeId π) = 0 := by
  apply (P.gauges π).apply_eq_iff_eq_symm_apply.mpr
  funext i
  refine Subtype.ext (AffineEquiv.ext fun a => ?_)
  rw [P.gauge_symm π]
  change a = insert π (P.A i) 0 + a
  rw [map_zero, zero_add]

/-- Actual composition adds the two Section 12.4 translation coefficients. -/
theorem gauges_comp (b d : P.Gauge π) :
    P.gauges π (P.gaugeComp π b d) = P.gauges π b + P.gauges π d := by
  apply (P.gauges π).apply_eq_iff_eq_symm_apply.mpr
  funext i
  refine Subtype.ext (AffineEquiv.ext fun a => ?_)
  rw [P.gauge_symm π]
  change (d i).val ((b i).val a) = insert π (P.A i) (P.gauges π b i + P.gauges π d i) + a
  rw [P.gauge_apply π d, P.gauge_apply π b, map_add, add_assoc, add_left_comm]

/-- Composing with the original comparison identifies the inverse coefficient
with the additive inverse in degree zero. -/
theorem gauges_inv (b : P.Gauge π) :
    P.gauges π (P.gaugeInv π b) = -(P.gauges π b) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← P.gauges_comp π, ← P.gauges_id π]
  apply congrArg (P.gauges π)
  funext i
  exact Subtype.ext (AffineEquiv.symm_trans_self (b i).val)

end Core

end SHIGURE.AffineReduction
