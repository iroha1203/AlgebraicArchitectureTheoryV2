import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairTangents

/-! # A nonzero mixed class in every characteristic for Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Test.PairPoint
open MvPolynomial Algebra
variable (k : Type) [CommRing k]

/-- The two tangent coordinates have zero product in the original ring. -/
theorem product_zero : (coords k).val 0 * (coords k).val 1 = 0 := by
  rw [coord,coord,← map_mul,← RingHom.mem_ker,TopLine.kernel,TopLine.mem,two_product]
  exact ⟨1,rfl⟩

/-- Each direction is tangent but the mixed class is nonzero.
The product of the lifts is unaffected by either pair correction. -/
theorem nonzero [Nontrivial k] :
    mixed (coords k) ⟨_,(directions k).1⟩ ⟨_,(directions k).2⟩ ≠ 0 := by
  intro h
  obtain ⟨w,hw⟩ := (mixed_zero _ _ _).mp h
  obtain ⟨g,hg⟩ := (pair_point_iff _ _ _ _).mpr hw
  have e := congrArg g (product_zero k)
  rw [map_zero,map_mul,hg,hg,pairAt_apply,pairAt_apply,at_origin] at e
  change pack₂ 0 1 0 (w 0) * pack₂ 0 0 1 (w 1) = pack₂ 0 0 0 0 at e
  rw [pack₂_mul,pack₂_eq] at e
  have z := e.2.2.2
  simp only [zero_mul,one_mul,mul_zero,zero_add,add_zero] at z
  exact one_ne_zero z

/-- With the second direction set to zero, a lift exists on the same ring. -/
theorem possible :
    ∃ g : First k →ₐ[k] Pair k,
      (pairTop k).project.comp g =
        (binaryPoint (coords k) ⟨_,(directions k).1⟩ 0).point :=
  (pair_lift _ _ _).mp (map_zero _)

end Test.PairPoint

end SHIGURE.Mixed
