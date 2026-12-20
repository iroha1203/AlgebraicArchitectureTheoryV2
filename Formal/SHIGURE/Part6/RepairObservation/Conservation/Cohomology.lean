import Formal.SHIGURE.Part6.RepairObservation.Conservation.Subquotients
import Formal.SHIGURE.Part4.Ariadne.FreezeQuotData

/-! # The cohomology factor of the frozen-coordinate filtration

## Implementation notes

The two projections are those of Theorem 11.23. Their square reads each
permitted cycle in the same coordinates, so the class quotient receives
the actual representatives of the middle factor.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
open Freeze
variable {G Z U : Submodule k V} {A B : Type*}
  [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B]
  (p : Projection G Z A) (s : Projection (G ⊓ U) (Z ⊓ U) B)
  (j : B →ₗ[k] A)
  (square : ∀ x : ↥(Z ⊓ U), j (s.q x) = p.q ⟨x.val, x.property.1⟩)

include square in
/-- The class of a cycle comes from the smaller cohomology group exactly
when it can be represented by a permitted cycle. -/
theorem class_mem (z : Z) : p.q z ∈ j.range ↔ z.val ∈ G ⊔ U := by
  rw [← mem_killedCycles U G Z p.le, killedCycles, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨x, rfl⟩ := s.onto a
    let y : Z := ⟨x.val, x.property.1⟩
    have hy : p.q z = p.q y := ha.symm.trans (square x)
    refine ⟨z - y, (p.zero (z - y)).mp ?_, y, x.property.2, sub_add_cancel _ _⟩
    rw [map_sub, hy, sub_self]
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨s.q ⟨y.val, y.property, hy⟩, ?_⟩
    rw [square, map_add, (p.zero x).mpr hx, zero_add]

/-- The second successive quotient is the cokernel of the actual map
on degree-one cohomology. -/
def classEquiv (p : Projection G Z A) (s : Projection (G ⊓ U) (Z ⊓ U) B)
    (j : B →ₗ[k] A)
    (square : ∀ x : ↥(Z ⊓ U), j (s.q x) = p.q ⟨x.val, x.property.1⟩) : middle U G Z ≃ₗ[k] (A ⧸ j.range) :=
  compare _ (j.range.mkQ.comp p.q) (toMiddle_onto U G Z)
    (j.range.mkQ_surjective.comp p.onto) fun z => by
      rw [toMiddle_zero, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, class_mem p s j square]

/-- The class comparison sends the image of a cycle to its cohomology class. -/
theorem classEquiv_apply (z : Z) :
    classEquiv p s j square (toMiddle U G Z z) = j.range.mkQ (p.q z) :=
  compare_apply _ _ _ _ _ z

end SHIGURE.Ariadne.Conservation
