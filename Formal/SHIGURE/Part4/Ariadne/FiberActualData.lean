import Formal.SHIGURE.Part4.Ariadne.FiberConeClass
import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # The homotopy fiber over a specified repair in Theorem 11.21

## Implementation notes

Use the endpoint fiber of Construction 8.8. The fixed target is a
discrete point and the comparison is an isomorphism to that point's
image. Replacing this isomorphism by equality would discard the
second variable in the equation of Theorem 11.21.
 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open ConstrainedChanges
variable (F : C ⟶ D) (k : Object D (F.f 2 δ))

/-- The actual categorical pullback over the specified correction. -/
abbrev Fiber := EndpointFiber (compare F δ) k

/-- The two equations defining objects of the fiber, in cone order. -/
abbrev Pairs := {p : D.X 0 × C.X 1 //
  C.d 1 2 p.2 = -δ ∧ k.value = F.f 1 p.2 + D.d 0 1 p.1}

/-- Read the specified isomorphism together with the source correction. -/
def read (x : Fiber F k) : Pairs F k :=
  ⟨(x.iso.hom.label,x.fst.value), x.fst.law, x.iso.hom.target⟩

/-- Rebuild the endpoint comparison from the two equations. -/
def realize (p : Pairs F k) : Fiber F k :=
  endpointFiberObj (compare F δ) k ⟨p.val.2,p.property.1⟩
    (asIso (show (compare F δ).obj ⟨p.val.2,p.property.1⟩ ⟶ k from
      ⟨p.val.1,p.property.2⟩))

/-- The pair of coordinates remembers the entire object, including
the chosen reidentification at the target. -/
def pairs : Fiber F k ≃ Pairs F k where
  toFun := read F k
  invFun := realize F k
  left_inv := by
    rintro ⟨a,⟨⟨⟩⟩,i⟩
    have h : asIso i.hom = i := Iso.ext rfl
    exact congrArg (endpointFiberObj (compare F δ) k a) h
  right_inv _ := rfl

/-- Theorem 11.21. Nonemptiness is equivalent to vanishing in the
first cohomology of the integer cone. -/
theorem nonempty_iff (h : C.d 2 3 δ = 0) :
    Nonempty (Fiber F k) ↔ Cone.obstruction F h k = 0 := by
  rw [Cone.obstruction_zero]
  constructor
  · rintro ⟨x⟩
    exact ⟨x.fst.value,x.iso.hom.label,(read F k x).property⟩
  · rintro ⟨a,b,ha,hb⟩
    exact ⟨realize F k ⟨(b,a),ha,hb⟩⟩

end SHIGURE.Ariadne.Recovery
