import Formal.SHIGURE.Part4.Ariadne.FiberClassesDifference

/-! # Lifting cocycles of the cone to the specified fiber -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open ConstrainedChanges
variable (F : C ⟶ D) (k : Object D (F.f 2 δ))
variable (x y z : Fiber F k)

/-- A zero difference class is equivalent to an actual reidentification
compatible with the two specified isomorphisms. -/
theorem gap_zero : gap F k y x = 0 ↔ Nonempty (x ⟶ y) := by
  rw [gap, project_zero _ 0 (-1) rfl]
  constructor
  · rintro ⟨a,ha⟩
    change C.X 0 at a
    exact ⟨(labels F k x y).symm ⟨-a,(change_iff F k x y (-a)).mp (by rwa [neg_neg])⟩⟩
  · rintro ⟨f⟩
    exact ⟨-(labels F k x y f).val,(change_iff F k x y _).mpr (labels F k x y f).property⟩

/-- Lift an arbitrary preimage of the marked pair to a fiber object. -/
def fromPoint (p : (Cone.complex F).X 0) (hp : (Cone.complex F).d 0 1 p = (k.value,δ)) :
    Fiber F k := realize F k ⟨p, (Cone.preimage F k p.1 p.2).mp hp⟩

/-- Translate the two coordinates together by a closed degree-zero cochain. -/
def addCycle (c : Cocycles (Cone.complex F) 0) : Fiber F k :=
  fromPoint F k (point F k x + c.val) (by
    have h : (Cone.complex F).d 0 1 c.val = 0 := c.property
    rw [map_add, h, add_zero, point_d])

/-- The lifted object has the requested difference even before taking classes. -/
theorem difference_add (c : Cocycles (Cone.complex F) 0) :
    difference F k (addCycle F k x c) x = c :=
  Subtype.ext (add_sub_cancel_left (point F k x) c.val)

/-- Every cohomology class occurs as a difference from any chosen object. -/
theorem gap_onto : Function.Surjective (fun y => gap F k y x) := by
  intro q
  obtain ⟨c, rfl⟩ := project_onto (Cone.complex F) 0 q
  exact ⟨addCycle F k x c, congrArg _ (difference_add F k x c)⟩

end SHIGURE.Ariadne.Recovery
