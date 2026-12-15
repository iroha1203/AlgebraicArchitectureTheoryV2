import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotBase

/-!
# A nonzero classical quotient lost under flat extension (Theorem 12.9)

The unit survives reduction modulo two, whereas its image under the
comparison with the extended quotient over the rationals is zero.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor.FlatChange

/-- Scalar extension to the rationals can kill a nonzero classical point coordinate. -/
theorem rational_unit :
    let I := Ideal.span {(2 : ℤ)}
    Ideal.Quotient.mk I 1 ≠ 0 ∧
      (factorIso ℚ I).hom (pure ℚ (X := factor I) 1 (Ideal.Quotient.mk I 1)) = 0 := by
  dsimp only
  constructor
  · rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    norm_num
  · rw [factorIso_pure, Ideal.Quotient.eq_zero_iff_mem, imageIdeal, Ideal.map_span,
      Set.image_singleton, Ideal.mem_span_singleton]
    norm_num

end SHIGURE.LawIntersection
