import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionTor
import Mathlib.Data.ZMod.Basic

/-!
# A nonzero intersection increment (Appendix C.8, Proposition C.10)

Implementation notes. The two integral lines have slopes zero and two.
Reduction modulo two identifies their generators. We work in the tensor
product used by `Gain` so that the first projection detects the class directly,
without choosing an identification of the whole tensor product with a plane.
-/

noncomputable section
namespace SHIGURE.Intersection
open scoped TensorProduct

/-- The horizontal line in the integral plane for the example of C.10. -/
abbrev horizontalLine : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {(1, 0)}

/-- The line of slope two in the same plane for the example of C.10. -/
abbrev slopeTwoLine : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {(1, 2)}

/-- The second coordinate forces the original intersection in C.10 to vanish. -/
theorem horizontalLine_inf_slopeTwoLine : horizontalLine ⊓ slopeTwoLine = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨hu, hv⟩ := Submodule.mem_inf.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu
  have h := congrArg Prod.snd ha
  change a • (0 : ℤ) = b • (2 : ℤ) at h
  rw [smul_zero, smul_eq_mul] at h
  have hb : b = 0 := (mul_eq_zero.mp h.symm).resolve_right (by decide)
  rw [Submodule.mem_bot, hb, zero_smul]

/-- The generators of the two lines coincide in the ambient tensor product of C.10. -/
private theorem slopeTwo_tmul_eq :
    (1 : ZMod 2) ⊗ₜ[ℤ] ((1, 2) : ℤ × ℤ) = (1 : ZMod 2) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ) := by
  have h : ((1, 2) : ℤ × ℤ) = (1, 0) + (2 : ℤ) • ((0, 1) : ℤ × ℤ) := by decide
  have htwo : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  rw [h, TensorProduct.tmul_add, ← TensorProduct.smul_tmul, htwo,
    TensorProduct.zero_tmul, add_zero]

/-- Projecting the common tensor in C.10 to the first coordinate recovers the unit. -/
private theorem horizontal_tmul_ne_zero :
    (1 : ZMod 2) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ) ≠ 0 := by
  intro h
  have hp := congrArg ((LinearMap.fst ℤ ℤ ℤ).lTensor (ZMod 2)) h
  rw [LinearMap.lTensor_tmul, LinearMap.fst_apply, map_zero] at hp
  change (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) = 0 at hp
  have he := congrArg (TensorProduct.rid ℤ (ZMod 2)) hp
  rw [TensorProduct.rid_tmul, one_smul, map_zero] at he
  exact one_ne_zero he

/-- Nonflat example of C.10. The common generator modulo two gives a nonzero
class in the quotient by the tensor image of the original intersection. -/
theorem gain_zmod_two_nontrivial :
    Nontrivial (Gain (ZMod 2) horizontalLine slopeTwoLine) := by
  let x : numerator (ZMod 2) horizontalLine slopeTwoLine :=
    ⟨(1 : ZMod 2) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ), by
      apply Submodule.mem_inf.mpr
      constructor
      · exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.mem_span_singleton_self _)
      · rw [← slopeTwo_tmul_eq]
        exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.mem_span_singleton_self _)⟩
  refine ⟨⟨Submodule.Quotient.mk x, 0, ?_⟩⟩
  intro h
  have hx : x ∈ denominator (ZMod 2) horizontalLine slopeTwoLine :=
    (Submodule.Quotient.mk_eq_zero _).mp h
  change x.val ∈ (horizontalLine ⊓ slopeTwoLine : Submodule ℤ (ℤ × ℤ)).baseChange (ZMod 2) at hx
  rw [horizontalLine_inf_slopeTwoLine, Submodule.baseChange_bot, Submodule.mem_bot] at hx
  exact horizontal_tmul_ne_zero hx

/-- The actual Tor cokernel of C.10 detects the new intersection. -/
theorem torQuot_zmod_two_nontrivial :
    Nontrivial (TorQuot (ZMod 2) horizontalLine slopeTwoLine) := by
  letI := gain_zmod_two_nontrivial
  exact (intersectionTor (ZMod 2) horizontalLine slopeTwoLine).injective.nontrivial

/-- Keeping the original scalars instead, the same pair gives zero increment. -/
theorem gain_int_subsingleton : Subsingleton (Gain ℤ horizontalLine slopeTwoLine) := by
  let U := horizontalLine
  let V := slopeTwoLine
  have hi : Function.Injective ((diagonal U V).baseChange ℤ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℤ)
      (diagonal U V) (diagonal_injective U V)
  constructor
  intro x y
  apply (gainEquiv ℤ U V).injective
  apply Subtype.ext
  apply hi
  exact (LinearMap.mem_ker.mp (gainEquiv ℤ U V x).property).trans
    (LinearMap.mem_ker.mp (gainEquiv ℤ U V y).property).symm

end SHIGURE.Intersection
