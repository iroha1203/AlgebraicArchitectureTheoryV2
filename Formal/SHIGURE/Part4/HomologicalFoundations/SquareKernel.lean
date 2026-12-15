import Formal.SHIGURE.Part4.HomologicalFoundations.NaivePull

/-!
# Square-zero kernels (Setting 12.1)

Implementation notes. An extension E records a surjective algebra map and
a set section. We use the conormal module of E for its canonical action
by the reduced ring. For a square-zero kernel the quotient onto this
module is bijective, so the elements can be read in the original ring.
-/

noncomputable section
namespace SHIGURE.SquareZero
open Algebra Algebra.Extension
universe u
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {E : Extension.{u} k R} (h : E.ker ^ 2 = ⊥)

include h in
/-- Two representatives in the square-zero kernel agree if their classes do. -/
theorem mk_injective : Function.Injective (Cotangent.mk (P := E)) := by
  intro x y he
  rw [Cotangent.mk_eq_mk_iff_sub_mem, h, Ideal.mem_bot, sub_eq_zero] at he
  exact Subtype.ext he

/-- Identify the actual kernel of the extension with its conormal module. -/
def kernelEquiv : E.ker ≃ₗ[E.Ring] E.Cotangent :=
  LinearEquiv.ofBijective (Cotangent.mk (P := E)) ⟨mk_injective h, Cotangent.mk_surjective⟩

/-- Read a coefficient as an element of the ring upstairs. -/
def includeCoeff : E.Cotangent →ₗ[E.Ring] E.Ring :=
  E.ker.subtype.comp (kernelEquiv h).symm.toLinearMap

/-- The representative in the kernel is recovered without a further quotient. -/
theorem includeCoeff_mk (x : E.ker) : includeCoeff h (Cotangent.mk x) = x.val :=
  congrArg Subtype.val ((kernelEquiv h).symm_apply_apply x)

/-- No information is lost by evaluating a coefficient in the ring. -/
theorem includeCoeff_injective : Function.Injective (includeCoeff h) :=
  Subtype.val_injective.comp (kernelEquiv h).symm.injective

/-- The image of every coefficient reduces to zero. -/
theorem reduce_coeff (m : E.Cotangent) : algebraMap E.Ring R (includeCoeff h m) = 0 :=
  ((kernelEquiv h).symm m).property

/-- The product of any two coefficients is zero. -/
theorem coeff_mul (x y : E.Cotangent) : includeCoeff h x * includeCoeff h y = 0 := by
  rw [← Ideal.mem_bot, ← h, pow_two]
  exact Ideal.mul_mem_mul ((kernelEquiv h).symm x).property ((kernelEquiv h).symm y).property

/-- Multiplication by any representative computes the reduced scalar action. -/
theorem includeCoeff_smul (x : E.Ring) (m : E.Cotangent) :
    includeCoeff h (algebraMap E.Ring R x • m) = x * includeCoeff h m := by
  rw [algebraMap_smul, map_smul, smul_eq_mul]


/-- Scheme-point lifts in Setting 12.1. The reduced point is the given
algebra map from A to R over k. -/
abbrev Lift (A : Type u) [CommRing A] [Algebra k A] [Algebra A R] (E : Extension.{u} k R) :=
  {g : A →ₐ[k] E.Ring // ∀ a, algebraMap E.Ring R (g a) = algebraMap A R a}

end SHIGURE.SquareZero
