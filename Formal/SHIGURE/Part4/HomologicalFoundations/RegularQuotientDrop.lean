import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientMap

/-! # Removing one relation with nonzero linear part (C.2) -/

namespace SHIGURE.RationalPoint

open IsLocalRing

variable {R T S : Type*} [CommRing R] [IsLocalRing R] [CommRing T] [IsLocalRing T]
  [CommRing S] [IsLocalRing S]

/-- In the induction for C.2, a multiple of a relation with nonzero linear part
lies in the square of the maximal ideal exactly when its coefficient is a nonunit. -/
theorem intersection_span_singleton {x : R} (hx : x ∈ maximalIdeal R)
    (hn : x ∉ maximalIdeal R ^ 2) :
    Ideal.span {x} ⊓ maximalIdeal R ^ 2 = maximalIdeal R * Ideal.span {x} := by
  refine le_antisymm ?_ (le_inf Ideal.mul_le_left ?_)
  · intro y hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy.1
    refine Ideal.mul_mem_mul ?_ (Ideal.mem_span_singleton_self x)
    rw [mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hn ((Ideal.unit_mul_mem_iff_mem _ hu).mp hy.2)
  · rw [pow_two]
    exact Ideal.mul_mono le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr hx)

/-- Induction step for C.2. If a surjection of local rings factors through the
quotient by one relation with nonzero linear part, the kernel intersection
criterion holds before the quotient exactly when it holds afterwards. -/
theorem intersection_drop (g : R →+* T) (h : T →+* S) (f : R →+* S)
    (hg : Function.Surjective g) (hh : Function.Surjective h) (he : h.comp g = f)
    {x : R} (hx : x ∈ maximalIdeal R) (hn : x ∉ maximalIdeal R ^ 2)
    (hgx : RingHom.ker g = Ideal.span {x}) :
    RingHom.ker f ⊓ maximalIdeal R ^ 2 = maximalIdeal R * RingHom.ker f ↔
    RingHom.ker h ⊓ maximalIdeal T ^ 2 = maximalIdeal T * RingHom.ker h := by
  have hf : Function.Surjective f := by
    rw [← he]
    exact hh.comp hg
  have hi : (RingHom.ker h).comap g = RingHom.ker f := by
    rw [RingHom.comap_ker, he]
  have hk : RingHom.ker g ≤ RingHom.ker f := by
    rw [← hi]
    exact Ideal.ker_le_comap g
  have hs : Ideal.map g (maximalIdeal R ^ 2) = maximalIdeal T ^ 2 := by
    rw [Ideal.map_pow, map_maximal g hg]
  have hp : Ideal.map g (maximalIdeal R * RingHom.ker f) = maximalIdeal T * RingHom.ker h := by
    rw [Ideal.map_mul, map_maximal g hg, ← hi, Ideal.map_comap_of_surjective g hg]
  -- Pulling the equality back adds ker g to both sides by the modular law.
  rw [← (Ideal.comap_injective_of_surjective g hg).eq_iff, Ideal.comap_inf,
    hi, ← hs, ← hp, Ideal.comap_map_of_surjective' g hg,
    Ideal.comap_map_of_surjective' g hg, ← inf_sup_assoc_of_le _ hk]
  constructor
  · intro e
    rw [e]
  · intro e
    have hm : maximalIdeal R * RingHom.ker f ≤ RingHom.ker f ⊓ maximalIdeal R ^ 2 := by
      refine le_inf Ideal.mul_le_left ?_
      rw [pow_two]
      exact Ideal.mul_mono le_rfl (kernel_le_maximal f hf)
    symm
    refine eq_of_le_of_inf_le_of_le_sup (z := RingHom.ker g) hm ?_ (le_sup_left.trans e.le)
    rw [inf_assoc, inf_comm (maximalIdeal R ^ 2), hgx, intersection_span_singleton hx hn]
    rw [← hgx]
    exact inf_le_right.trans (Ideal.mul_mono le_rfl hk)

end SHIGURE.RationalPoint
