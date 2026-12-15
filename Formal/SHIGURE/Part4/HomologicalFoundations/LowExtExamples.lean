import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtResidual
import Formal.SHIGURE.Part4.HomologicalFoundations.JetClass

/-!
# Quadratic and cubic obstructions in the full Ext group (Example 12.3)

The two specified Ext classes have different vanishing behavior for
the same coefficient extension and the two indicated points.
-/

namespace SHIGURE.Cotangent
open CategoryTheory Jet
universe u

/-- On the quadratic algebra the Ext class vanishes precisely over the zero ring. -/
theorem square_ext_zero_iff (k : Type u) [CommRing k] :
    specifiedExt (CommAlgCat.of k (RingAt k 2)) (AlgHom.id k _) (reduce k)
      (reduce_surjective k) = 0 ↔ Subsingleton k := by
  rw [specifiedExt_zero_iff _ _ _ _ (reduce_square k)]
  exact square_lift_iff k

/-- On the cubic algebra the original point lifts by the identity. -/
theorem cube_ext_zero (k : Type u) [CommRing k] :
    specifiedExt (CommAlgCat.of k (RingAt k 3)) (reduce k) (reduce k)
      (reduce_surjective k) = 0 :=
  (specifiedExt_zero_iff _ _ _ _ (reduce_square k)).mpr ⟨AlgHom.id _ _, rfl⟩

/-- A nonzero and a zero specified class with the same reduction over the integers. -/
theorem integer_ext_contrast :
    specifiedExt (CommAlgCat.of ℤ (RingAt ℤ 2)) (AlgHom.id ℤ _) (reduce ℤ)
      (reduce_surjective ℤ) ≠ 0 ∧
    specifiedExt (CommAlgCat.of ℤ (RingAt ℤ 3)) (reduce ℤ) (reduce ℤ)
      (reduce_surjective ℤ) = 0 :=
  ⟨fun h => not_subsingleton ℤ ((square_ext_zero_iff ℤ).mp h), cube_ext_zero ℤ⟩

end SHIGURE.Cotangent
