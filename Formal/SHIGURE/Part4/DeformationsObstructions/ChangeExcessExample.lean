import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeExcessModel
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing

/-!
# A class lost under flat extension (Theorem 12.9)

In the self-intersection of (2), the element 2 survives modulo (4).
The rational extension loses the whole intersection quotient.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor DerivedTensor.FlatChange
open scoped nonZeroDivisors

/-- A nonzero class in the self-intersection that vanishes after extension. -/
theorem rational_excess :
    let I := Ideal.span {(2 : ℤ)}
    let x : ↥(I ⊓ I) := ⟨2, Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩
    (Submodule.Quotient.mk x : excess I I) ≠ 0 ∧
      Limits.IsZero ((extend ℤ ℚ).obj (ModuleCat.of ℤ (excess I I))) := by
  intro I x
  constructor
  · rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ (2 : ℤ) ∈ I * I
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton]
    norm_num
  · letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ ℤ⁰
    let K := imageIdeal ℚ I
    refine (excessIso ℚ I I).isZero_iff.mpr ((firstIso K K).isZero_iff.mp ?_)
    exact tor_flat _ _ 0

end SHIGURE.LawIntersection
