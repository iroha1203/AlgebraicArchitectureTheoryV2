import Mathlib.Tactic.LinearCombination
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkMap

/-!
# Surjectivity onto the cotangent space of a chart (Theorem 12.4)

A fraction in the maximal ideal can be replaced, modulo its square, by
the numerator divided by the constant value of the denominator.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial RationalPoint IsLocalRing
variable {k ι : Type*} [Field k] (x : ι → k)

/-- The inverse of a denominator is needed only at the point itself. -/
theorem clear_denominator (z : Ambient x) (hz : z ∈ maximalIdeal (Ambient x)) :
    ∃ p ∈ pointIdeal x, z - algebraMap _ (Ambient x) p ∈ maximalIdeal (Ambient x) ^ 2 := by
  obtain ⟨⟨p, b⟩, he⟩ := IsLocalization.surj (pointIdeal x).primeCompl z
  let g := algebraMap (MvPolynomial ι k) (Ambient x)
  change z * g b.val = g p at he
  have hn : aeval x b.val ≠ 0 := b.property
  have hp : p ∈ pointIdeal x := by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff (Ambient x) (pointIdeal x) p).mp
    rw [← he]
    exact Ideal.mul_mem_right _ _ hz
  refine ⟨p * C (aeval x b.val)⁻¹, Ideal.mul_mem_right _ _ hp, ?_⟩
  have hb : g (b.val - C (aeval x b.val)) ∈ maximalIdeal (Ambient x) := by
    rw [← map_point x]
    exact Ideal.mem_map_of_mem _ (centered_mem x b.val)
  have hm := Ideal.mul_mem_mul hz hb
  rw [← pow_two] at hm
  have hi : g (C (aeval x b.val)) * g (C (aeval x b.val)⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hn, map_one, map_one]
  change z - g _ ∈ _
  rw [map_mul, ← he]
  convert Ideal.mul_mem_right (g (C (aeval x b.val)⁻¹)) _ ((maximalIdeal (Ambient x) ^ 2 :
    Ideal _).neg_mem hm) using 1
  rw [map_sub]
  linear_combination -z * hi

variable [Fintype ι]

/-- Linear polynomials already represent every cotangent vector in the ambient ring. -/
theorem linear_representative (z : Ambient x) (hz : z ∈ maximalIdeal (Ambient x)) :
    ∃ v : ι → k, z - algebraMap _ (Ambient x) (linearPart x v) ∈
      maximalIdeal (Ambient x) ^ 2 := by
  obtain ⟨p, hp, hm⟩ := clear_denominator x z hz
  have hr := remainder_mem x p
  change aeval x p = 0 at hp
  rw [hp, map_zero, sub_zero] at hr
  have h := Ideal.mem_map_of_mem (algebraMap _ (Ambient x)) hr
  rw [map_sub, Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal] at h
  exact ⟨row x p, by simpa only [sub_add_sub_cancel] using Ideal.add_mem _ hm h⟩

/-- Passing to any local quotient preserves surjectivity onto the cotangent space. -/
theorem surjective_toFiber {S : Type*} [CommRing S] [IsLocalRing S] [Algebra k S]
    [Algebra (Ambient x) S] [IsScalarTower k (Ambient x) S]
    (hs : Function.Surjective (algebraMap (Ambient x) S)) :
    Function.Surjective (toFiber x hs) := by
  intro c
  obtain ⟨⟨s, hs'⟩, rfl⟩ := Ideal.toCotangent_surjective (maximalIdeal S) c
  obtain ⟨z, rfl⟩ := hs s
  rw [← Ideal.mem_comap, comap_maximal _ hs] at hs'
  obtain ⟨v, hv⟩ := linear_representative x z hs'
  refine ⟨v, Eq.symm ((Ideal.toCotangent_eq _).mpr ?_)⟩
  have h := Ideal.mem_map_of_mem (algebraMap (Ambient x) S) hv
  rw [map_sub, Ideal.map_pow, map_maximal _ hs] at h
  exact h

end SHIGURE.FirstOrder
