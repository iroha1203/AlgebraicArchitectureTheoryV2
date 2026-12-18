import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalBasis

/-! # The relative differential of the universal equations in Proposition 13.7 -/

namespace SHIGURE.Universal
open MvPolynomial Algebra

/-- Use the scalar action of the presentation on the tensor product. -/
noncomputable def formModule {B : Type} [CommRing B] [Algebra S B]
    (H : Generators S B ℕ) : Module B H.toExtension.CotangentSpace := inferInstance

/-- The parameters belong to the base ring, so their relative differentials vanish.
The sign of `classAt` gives the correction operator `-d` after dualizing. -/
theorem differential_at {B : Type} [CommRing B] [Algebra S B] (H : Generators S B ℕ)
    (n : ℕ) (x : H.toExtension.ker) (hx : x.val = f n) :
    H.toExtension.cotangentComplex (Extension.Cotangent.mk x) =
      -(H.cotangentSpaceBasis n) +
        (H.cotangentSpaceBasis (n+1) + H.cotangentSpaceBasis (n+1)) := by
  let D := KaehlerDifferential.D S P
  have hy : D (C (y n)) = 0 := D.map_algebraMap (y n)
  have h : KaehlerDifferential.D S H.toExtension.Ring x.val =
      -D (X n) + (D (X (n+1)) + D (X (n+1))) := by
    rw [hx]
    change D (f n) = _
    rw [f_eq, two_mul, map_add, map_sub, hy, zero_sub, map_add]
  rw [Extension.cotangentComplex_mk, h, TensorProduct.tmul_add,
    TensorProduct.tmul_neg, TensorProduct.tmul_add, H.cotangentSpaceBasis_apply n,
    H.cotangentSpaceBasis_apply (n+1)]
  rfl

/-- Differential on the signed generators of the specified presentation. -/
theorem differential (n : ℕ) :
    G.toExtension.cotangentComplex (classAt n) =
      -(G.cotangentSpaceBasis n) +
        (G.cotangentSpaceBasis (n+1) + G.cotangentSpaceBasis (n+1)) :=
  differential_at G n (relationAt n) rfl

end SHIGURE.Universal
