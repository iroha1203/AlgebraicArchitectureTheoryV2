import Formal.SHIGURE.Part4.Ariadne.FiberInputTest
import Formal.SHIGURE.Part4.Ariadne.FiberActualData

/-! # Two prescribed repairs for the same comparison in Theorem 11.21

Both complexes have integer coefficients and zero differential. With the
comparison and defect fixed at zero, the second fiber equation forces the
prescribed repair to vanish, even though every integer is a valid repair.
-/

noncomputable section
namespace SHIGURE.Ariadne.Recovery.Test
open CategoryTheory

/-- The zero differential makes one a target repair for the same defect as
`origin` in Theorem 11.21. -/
def unitTarget : Object complex (0 : ℤ) where
  value := (1 : ℤ)
  law := by rw [diff 1]; exact (neg_zero : -(0 : ℤ) = 0).symm

/-- In Theorem 11.21 the zero correction and zero label lift the zero target. -/
theorem fiber_zero_nonempty :
    Nonempty (Fiber (δ := (0 : ℤ)) (0 : complex ⟶ complex) origin) := by
  refine ⟨realize (δ := (0 : ℤ)) (0 : complex ⟶ complex) origin
    ⟨((0 : ℤ), origin.value), origin.law, ?_⟩⟩
  rw [diff 0]
  exact (add_zero (0 : ℤ)).symm

/-- In Theorem 11.21 no reidentification can carry the zero image to one. -/
theorem fiber_one_empty :
    IsEmpty (Fiber (δ := (0 : ℤ)) (0 : complex ⟶ complex) unitTarget) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, _, h⟩ := read (δ := (0 : ℤ)) (0 : complex ⟶ complex) unitTarget x
  rw [diff 0] at h
  exact (by decide : (1 : ℤ) ≠ 0 + 0) h

/-- The explicit lift in Theorem 11.21 kills the class of the pair (0, 0). -/
theorem obstruction_zero_target :
    Cone.obstruction (δ := (0 : ℤ)) (0 : complex ⟶ complex) (closed 0) origin = 0 :=
  (nonempty_iff (δ := (0 : ℤ)) (0 : complex ⟶ complex) origin (closed 0)).mp fiber_zero_nonempty

/-- The empty fiber in Theorem 11.21 detects the nonzero class of (1, 0). -/
theorem obstruction_one_target :
    Cone.obstruction (δ := (0 : ℤ)) (0 : complex ⟶ complex) (closed 0) unitTarget ≠ 0 := by
  intro h
  obtain ⟨x⟩ := (nonempty_iff (δ := (0 : ℤ)) (0 : complex ⟶ complex) unitTarget (closed 0)).mpr h
  exact fiber_one_empty.false x

end SHIGURE.Ariadne.Recovery.Test
