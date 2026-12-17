import Formal.SHIGURE.Part4.Ariadne.FiberActualArrows
import Mathlib.CategoryTheory.IsomorphismClasses

/-! # The difference of objects over the specified repair in Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open ConstrainedChanges
variable (F : C ⟶ D) (k : Object D (F.f 2 δ))
variable (x y z : Fiber F k)

/-- Work in the degree-zero group of the cone itself. -/
def point : (Cone.complex F).X 0 := (read F k x).val

/-- Every object maps to the same marked pair. -/
theorem point_d : (Cone.complex F).d 0 1 (point F k x) = (k.value, δ) :=
  (Cone.preimage F k _ _).mpr (read F k x).property

/-- The difference of actual objects, with target label first. -/
def difference : Cocycles (Cone.complex F) 0 :=
  ⟨point F k x - point F k y, by
    change (Cone.complex F).d 0 1 (point F k x - point F k y) = 0
    rw [map_sub, point_d, point_d, sub_self]⟩

/-- The class of the difference is computed in degree zero. -/
def gap : (Cone.complex F).homology 0 :=
  project (Cone.complex F) 0 (difference F k x y)

/-- Differences are additive along each intermediate object. -/
theorem gap_add : gap F k x y + gap F k y z = gap F k x z := by
  rw [gap, gap, gap, ← map_add]
  exact congrArg _ (Subtype.ext (sub_add_sub_cancel _ _ _))

/-- A label a acts by minus the cone differential, including the sign
on the second coordinate. -/
theorem change_iff (a : C.X 0) :
    (Cone.complex F).d (-1) 0 (-a) = (difference F k y x).val ↔
      y.fst.value = x.fst.value + C.d 0 1 a ∧
      y.iso.hom.label = x.iso.hom.label - F.f 0 a := by
  rw [show (Cone.complex F).d (-1) 0 = Cone.diff F (-1) from Cone.complex_d F (-1)]
  change (F.f 0 (-a), -C.d 0 1 (-a)) =
    (y.iso.hom.label - x.iso.hom.label, y.fst.value - x.fst.value) ↔ _
  rw [Prod.mk.injEq, map_neg, map_neg, neg_neg, and_comm]
  constructor
  · rintro ⟨e,f⟩
    rw [sub_eq_add_neg x.iso.hom.label, e, f]
    constructor <;> abel
  · rintro ⟨e,f⟩
    rw [e, f]
    constructor <;> abel

end SHIGURE.Ariadne.Recovery
