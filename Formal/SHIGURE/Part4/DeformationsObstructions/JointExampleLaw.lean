import Formal.SHIGURE.Part4.DeformationsObstructions.JointPoints

/-!
# Coordinate equations as primitive Laws (Theorem 12.9 and Example 12.10)

Use the single-input domain of Example 5.7 with the equation q = 0.
The ambient value is a parameter, allowing the same primitive Law to
cut out either axis or the origin on the affine line.
-/

noncomputable section
namespace SHIGURE.LawIntersection.Family
open Quantities
universe u
variable (k : Type u) [CommRing k] {sig : Signature.{u}} (A : Structure sig)
  {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]

/-- The required equality tests the quantity itself against zero. -/
def coordinateLaw : Presentation k A where
  Quantity := PUnit
  Domain _ := PUnit
  Law := PUnit
  Input _ := PUnit
  left _ _ := .quantity ⟨PUnit.unit, PUnit.unit⟩
  right _ _ := .scalar 0

/-- The primitive Law with ambient quantity b. -/
def coordinate (b : B) : Family k B :=
  ⟨sig, A, coordinateLaw k A, fun _ _ => b⟩

/-- The evaluated residual really generates the principal ideal (b). -/
theorem coordinate_ideal (b : B) :
    (coordinate k A b).ideal = Ideal.span {b} := by
  have aux (l : (coordinateLaw k A).Law) (e : (coordinateLaw k A).Input l) :
      (coordinateLaw k A).evaluate (fun _ _ => b) ((coordinateLaw k A).residual l e) = b := by
    rw [Presentation.evaluate_residual]
    change b - algebraMap k B 0 = b
    rw [map_zero, sub_zero]
  apply le_antisymm
  · apply ((coordinate k A b).ideal_le _).mpr
    exact fun l e => (aux l e).symm ▸ Ideal.subset_span (Set.mem_singleton b)
  · apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    have h := ((coordinate k A b).ideal_le _).mp le_rfl PUnit.unit PUnit.unit
    change (coordinateLaw k A).evaluate (fun _ _ => b)
      ((coordinateLaw k A).residual PUnit.unit PUnit.unit) ∈ (coordinate k A b).ideal at h
    rwa [aux] at h

/-- For two such families the solution tests both ambient coordinates. -/
theorem coordinates_iff (b c : B) (p : B →ₐ[k] R) :
    (coordinate k A b).ideal ⊔ (coordinate k A c).ideal ≤ RingHom.ker p ↔
      p b = 0 ∧ p c = 0 := by
  rw [coordinate_ideal, coordinate_ideal, sup_le_iff, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  rfl

end SHIGURE.LawIntersection.Family
