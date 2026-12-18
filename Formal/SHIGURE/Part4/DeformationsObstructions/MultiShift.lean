import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTriplePoint

/-! # Rechoosing the three pair corrections in Theorem 12.16(2) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] {S : Generators k A ι}
variable [Fintype ι] {u v w : Tangent S}
namespace Corrections
variable (c : Corrections S u v w)

omit [IsScalarTower k A k] [Fintype ι] in
/-- Adding a tangent direction to one solution leaves its pair law unchanged. -/
theorem adjust {t : Ambient ι k} {f : Functional S}
    (e : jacobian S t + f = 0) (a : Tangent S) :
    jacobian S (t + a.val) + f = 0 := by
  rw [map_add,LinearMap.mem_ker.mp a.property,add_zero,e]

/-- The three tangent shifts a, b, d are indexed by 12, 13, 23. -/
@[simps -fullyApplied] def shift (a b d : Tangent S) : Corrections S u v w where
  x := c.x + a.val
  y := c.y + b.val
  z := c.z + d.val
  xy := adjust c.xy a
  xz := adjust c.xz b
  yz := adjust c.yz d

omit [IsScalarTower k A k] [Fintype ι] in
/-- Two solutions to the same pair law differ by a tangent vector. -/
theorem difference {s t : Ambient ι k} {f : Functional S}
    (e : jacobian S s + f = 0) (h : jacobian S t + f = 0) :
    t - s ∈ Tangent S := by
  rw [LinearMap.mem_ker,map_sub,add_right_cancel (h.trans e.symm),sub_self]

/-- All simultaneous choices are obtained this way. -/
theorem shift_onto (c' : Corrections S u v w) :
    ∃ a b d, c.shift a b d = c' := by
  refine ⟨⟨_,difference c.xy c'.xy⟩,⟨_,difference c.xz c'.xz⟩,⟨_,difference c.yz c'.yz⟩,?_⟩
  cases c'
  rw [shift,Corrections.mk.injEq]
  exact ⟨add_sub_cancel _ _,add_sub_cancel _ _,add_sub_cancel _ _⟩

end Corrections

end SHIGURE.Mixed
