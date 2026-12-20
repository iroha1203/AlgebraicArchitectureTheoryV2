import Formal.SHIGURE.Part6.ObservationSufficiency.Uniform
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic

/-! # Testing field points versus testing every algebra

## Implementation notes

The same polynomial identity works on the two-element field but fails
at the indeterminate of its polynomial algebra. Zero gives a control
parameter over exactly the same class of test rings.
-/

namespace SHIGURE.Query.FieldPoints

open CategoryTheory Polynomial

/-- One observation value over every coefficient ring. -/
def constant : forget CommRingCat.{0} ⟶ (Functor.const _).obj Unit where
  app _ := fun _ => ()
  naturality _ _ _ := rfl

/-- The observation has no restriction on the input. -/
theorem constant_apply (S : CommRingCat.{0}) (x : S) :
    constant.app S x = () := rfl

/-- The primitive test is the equation c x² = c x. -/
def test (S : CommRingCat.{0}) (x c : S) : Prop := c * x ^ 2 = c * x

/-- Every point over the starting field passes for parameter one. -/
theorem passes (x : ZMod 2) :
    test (.of (ZMod 2)) x 1 := by
  change (1 : ZMod 2) * x ^ 2 = 1 * x
  exact (by decide : ∀ z : ZMod 2, 1 * z ^ 2 = 1 * z) x

/-- A point over the polynomial algebra fails the same test. -/
theorem fails : ¬ test (.of (ZMod 2)[X]) X 1 := by
  change ¬ (1 : (ZMod 2)[X]) * X ^ 2 = 1 * X
  intro h
  rw [one_mul, one_mul] at h
  have e := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) h
  simp only [coeff_X_pow, coeff_X, (by decide : (1 : ℕ) ≠ 2), if_false, if_true] at e
  exact zero_ne_one e

/-- Section 20.3. Even testing all points of one field may miss a failure
over an algebra of that field. -/
theorem not_uniform :
    ¬ Uniform (R := .of (ZMod 2)) (C := forget CommRingCat) constant test () 1 := by
  intro h
  let f := CommRingCat.ofHom (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
  have h' : test (.of (ZMod 2)[X]) X (f.hom 1) := h _ f X rfl
  rw [map_one] at h'
  exact fails h'

/-- Parameter zero works on the same fiber after every base change. -/
theorem zero_uniform :
    Uniform (R := .of (ZMod 2)) (C := forget CommRingCat) constant test () 0 := by
  intro S f x _
  change f.hom 0 * x ^ 2 = f.hom 0 * x
  rw [map_zero, zero_mul, zero_mul]

end SHIGURE.Query.FieldPoints
