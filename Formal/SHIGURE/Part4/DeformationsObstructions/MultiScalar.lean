import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCoefficient

/-! # Scalar action on the kernel at a point in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
open Algebra SquareZero
namespace TopLine
variable (L : TopLine k B)

/-- Addition in the kernel adds the scalar coefficients. -/
theorem put_add (s t : k) : L.put (s+t) = L.put s + L.put t := by
  apply includeCoeff_injective L.square_extension
  rw [map_add,L.include_put,L.include_put,L.include_put,map_add]

variable {A : Type u} [CommRing A] [Algebra A k] [Algebra A L.Lower]

/-- Compatibility with the fixed point is precisely what makes the
coefficient identification A-linear in Theorem 12.2. -/
def scalar (h : ∀ a : A, L.base (algebraMap A L.Lower a) = algebraMap A k a) :
    k ≃ₗ[A] L.extension.Cotangent :=
  LinearEquiv.ofBijective
    { toFun := L.put
      map_add' := L.put_add
      map_smul' := by
        intro a t
        change L.put (a • t) = a • L.put t
        rw [← algebraMap_smul L.Lower a (L.put t),L.smul_put,h,Algebra.smul_def] }
    L.bijective

/-- Read the scalar image in the original parameter ring. -/
theorem scalar_value (h : ∀ a : A, L.base (algebraMap A L.Lower a) = algebraMap A k a)
    (t : k) :
    includeCoeff L.square_extension (L.scalar h t) = L.line t := L.include_put t

end TopLine

end SHIGURE.Mixed
