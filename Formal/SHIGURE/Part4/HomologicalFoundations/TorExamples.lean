import Formal.SHIGURE.Part4.HomologicalFoundations.TorLow
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.ZMod.Basic

/-!
# Two values of the Tor connecting map (Appendix C.3)

Implementation notes. Use the same short exact sequence of coefficients
for both computations. Multiplication by two gives a free source, so the
right unitor detects the kernel element after tensoring with ℤ/2ℤ. Exactness
at the ordinary tensor product identifies this kernel with the image of
the connecting map used in Proposition C.10.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory MonoidalCategory
open scoped TensorProduct

/-- Reduction modulo two kills precisely the multiples of two. -/
private theorem exact_modTwo :
    Function.Exact (LinearMap.mul ℤ ℤ 2) (Algebra.linearMap ℤ (ZMod 2)) := by
  intro y
  change (y : ZMod 2) = 0 ↔ ∃ x : ℤ, 2 * x = y
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_def]
  exact exists_congr fun _ => eq_comm

/-- The coefficient sequence ℤ → ℤ → ℤ/2ℤ used to test the map in C.3. -/
def modTwoSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.mul ℤ ℤ 2))
    (ModuleCat.ofHom (Algebra.linearMap ℤ (ZMod 2)))
    (ModuleCat.hom_ext (DFunLike.ext _ _ exact_modTwo.apply_apply_eq_zero))

/-- Multiplication by two is injective and reduction modulo two is onto. -/
theorem modTwoSequence_shortExact : modTwoSequence.ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr exact_modTwo
  mono_f := (ModuleCat.mono_iff_injective _).mpr (by
    change Function.Injective (fun x : ℤ => 2 * x)
    exact fun _ _ h => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (ZMod.intCast_surjective (n := 2))

/-- The generator of ℤ/2ℤ ⊗ ℤ is killed by the tensor of multiplication by two. -/
private theorem modTwo_tensor_kernel :
    (LinearMap.mul ℤ ℤ 2).lTensor (ZMod 2) ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
  apply (TensorProduct.rid ℤ (ZMod 2)).injective
  have htwo : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [LinearMap.lTensor_tmul, LinearMap.mul_apply', mul_one, TensorProduct.rid_tmul,
    map_zero, zsmul_eq_mul, mul_one, htwo]

/-- Exactness lifts the nonzero tensor 1 ⊗ 1 to Tor₁(ℤ/2ℤ, ℤ/2ℤ). -/
theorem connecting_modTwo_ne_zero :
    connecting (ModuleCat.of ℤ (ZMod 2)) modTwoSequence_shortExact ≠ 0 := by
  intro hz
  have he := exact_connecting (ModuleCat.of ℤ (ZMod 2)) modTwoSequence_shortExact
  obtain ⟨y, hy⟩ := (he ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ))).mp modTwo_tensor_kernel
  rw [hz] at hy
  change (0 : TensorProduct ℤ (ZMod 2) ℤ) = (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) at hy
  have h := congrArg (TensorProduct.rid ℤ (ZMod 2)) hy
  rw [map_zero, TensorProduct.rid_tmul, one_smul] at h
  exact zero_ne_one h

/-- With the same coefficient sequence, tensoring with ℤ keeps the injection. -/
theorem connecting_int_eq_zero :
    connecting (ModuleCat.of ℤ ℤ) modTwoSequence_shortExact = 0 := by
  letI : Module.Flat ℤ (ModuleCat.of ℤ ℤ) := inferInstanceAs (Module.Flat ℤ ℤ)
  exact connecting_eq_zero_of_flat _ modTwoSequence_shortExact

end SHIGURE.DerivedTensor
