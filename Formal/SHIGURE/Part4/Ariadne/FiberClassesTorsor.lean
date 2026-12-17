import Formal.SHIGURE.Part4.Ariadne.FiberClassesQuotient
import Mathlib.Algebra.AddTorsor.Defs

/-! # The canonical action of degree-zero cone cohomology in Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open ConstrainedChanges
variable (F : C ⟶ D) (k : Object D (F.f 2 δ))
variable (p q : Classes F k) (c : (Cone.complex F).homology 0)

/-- Translate a component by the given degree-zero class. -/
def shift (c : (Cone.complex F).homology 0) (p : Classes F k) : Classes F k :=
  (Equiv.ofBijective _ (class_diff_bijective F k p)).symm c

/-- The translation realizes the requested class. -/
theorem diff_shift : classDiff F k (shift F k c p) p = c :=
  (Equiv.ofBijective _ (class_diff_bijective F k p)).apply_symm_apply c

/-- The unique shift to another component is the difference of classes. -/
theorem shift_diff : shift F k (classDiff F k q p) p = q :=
  (Equiv.ofBijective _ (class_diff_bijective F k p)).symm_apply_apply q

/-- On representatives this adds the chosen cocycle to both entries. -/
theorem shift_component (x : Fiber F k) (z : Cocycles (Cone.complex F) 0) :
    shift F k (project (Cone.complex F) 0 z) (component F k x) =
      component F k (addCycle F k x z) := by
  apply (class_diff_bijective F k (component F k x)).injective
  change classDiff _ _ _ _ = gap F k (addCycle F k x z) x
  rw [diff_shift, gap, difference_add]

/-- Theorem 11.21. The actual isomorphism classes form a torsor whenever
there is at least one object in the fiber. -/
def torsor (h : Nonempty (Fiber F k)) :
    AddTorsor ((Cone.complex F).homology 0) (Classes F k) where
  nonempty := h.map (component F k)
  vadd := shift F k
  vsub := classDiff F k
  zero_vadd a := (class_diff_zero F k _ _).mp (diff_shift F k a 0)
  add_vadd c d a := by
    apply (class_diff_bijective F k a).injective
    change classDiff F k (shift F k (c + d) a) a =
      classDiff F k (shift F k c (shift F k d a)) a
    rw [diff_shift, ← class_diff_add F k _ (shift F k d a) a, diff_shift, diff_shift]
  vsub_vadd' a b := shift_diff F k b a
  vadd_vsub' c a := diff_shift F k a c

end SHIGURE.Ariadne.Recovery
