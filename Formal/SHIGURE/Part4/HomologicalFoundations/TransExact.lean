import Mathlib.RingTheory.Kaehler.Basic

/-!
# Degreewise exactness for transitivity (Appendix C.1, comparison 3)

For a tower `k → P → Q` in one degree of a resolution, extend the sequence
of differentials along the augmentation `Q → A`. Right exactness needs no
flatness. A splitting over `Q` suffices for injectivity after extension.
-/

namespace SHIGURE.Transitivity

open scoped TensorProduct

variable (k P Q A : Type*) [CommRing k] [CommRing P] [CommRing Q] [CommRing A]
  [Algebra k P] [Algebra k Q] [Algebra P Q] [IsScalarTower k P Q] [Algebra Q A]

/-- In C.1, comparison 3, the projection onto relative differentials remains
surjective for any choice of coefficients along the augmentation. -/
theorem surjective_baseChange :
    Function.Surjective ((KaehlerDifferential.map k P Q Q).baseChange A) :=
  LinearMap.lTensor_surjective A (KaehlerDifferential.map_surjective k P Q)

/-- The middle term of the degreewise sequence in C.1, comparison 3, is exact
after extending scalars, by right exactness of tensoring with `A` over `Q`. -/
theorem exact_baseChange :
    Function.Exact ((KaehlerDifferential.mapBaseChange k P Q).baseChange A)
      ((KaehlerDifferential.map k P Q Q).baseChange A) :=
  lTensor_exact A (KaehlerDifferential.exact_mapBaseChange_map k P Q)
    (KaehlerDifferential.map_surjective k P Q)

/-- For the left term in C.1, comparison 3, transport a degreewise retraction
over `Q` through extension of scalars. This isolates the splitting to be
constructed for polynomial stages from the choice of augmentation. -/
theorem injective_baseChange_of_leftInverse
    (r : Ω[Q⁄k] →ₗ[Q] Q ⊗[P] Ω[P⁄k])
    (hr : Function.LeftInverse r (KaehlerDifferential.mapBaseChange k P Q)) :
    Function.Injective ((KaehlerDifferential.mapBaseChange k P Q).baseChange A) := by
  have h : r.comp (KaehlerDifferential.mapBaseChange k P Q) = LinearMap.id :=
    LinearMap.ext fun x => hr x
  apply LinearMap.injective_of_comp_eq_id _ (r.baseChange A)
  rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_id]

end SHIGURE.Transitivity
