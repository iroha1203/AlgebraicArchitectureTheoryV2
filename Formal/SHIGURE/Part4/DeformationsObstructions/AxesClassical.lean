import Formal.SHIGURE.Part4.DeformationsObstructions.AxesPlane

/-!
# The common point of the two axes (Example 12.10)

The sum ideal gives evaluation at both zero coordinates. This identifies
the full classical quotient algebra, including its algebra structure.
-/

noncomputable section
namespace SHIGURE.LawIntersection.Axes
open Polynomial CategoryTheory

universe u
variable (k : Type u) [Field k]

/-- The two axes meet at a single reduced point over k. -/
def planePoint : (k[X][X] ⧸ (horizontal k ⊔ vertical k)) ≃ₐ[k] k :=
  (Ideal.quotientEquivAlgOfEq k
    (J := Ideal.span {(C (X - C 0) : k[X][X]), X - C 0}) (by
      rw [horizontal_eq, vertical, Ideal.span_insert]
      simp)).trans (quotientSpanCXSubCXSubCAlgEquiv (x := 0) (y := 0))

/-- Both coordinates vanish at the point of the classical intersection. -/
theorem plane_coordinates :
    planePoint k (Ideal.Quotient.mk _ (C X)) = 0 ∧
    planePoint k (Ideal.Quotient.mk _ X) = 0 := by
  have hx : (C X : k[X][X]) ∈ horizontal k := by
    rw [horizontal_eq, Ideal.mem_span_singleton]
  have hy : (X : k[X][X]) ∈ vertical k := by
    rw [vertical, Ideal.mem_span_singleton]
  constructor
  · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hx), map_zero]
  · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right hy), map_zero]

end SHIGURE.LawIntersection.Axes
