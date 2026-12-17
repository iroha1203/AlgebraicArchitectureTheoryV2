import Formal.SHIGURE.Part4.Ariadne.EffectiveData

/-! # Finite scalar tests for objects and arrows in Theorem 11.7, step 5 -/

namespace SHIGURE.Ariadne.Effective
open Blocks
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B) (T : Y →ₗ[k] X)
variable [DecidableEq k]

/-- Compare coordinates using the available field zero test. The row
list will be taken from a finite basis in step 5. -/
def equal (forms : List (Y →ₗ[k] k)) (x y : Y) : Bool :=
  forms.all fun a => decide (a x = a y)

/-- Direct evaluation of the original block equation in Theorem 11.7. -/
def primitive (rows : List (Y →ₗ[k] k)) (p : X × Z) : Bool :=
  equal rows (A.D p.1 + A.F p.2) A.r

/-- Test the public relation and internal kernel in (11.9) without
choosing an origin in the possibly empty affine relation. -/
def valid (rows : List (Y →ₗ[k] k)) (p : Z × X) : Bool :=
  let y := A.r - A.F p.1
  equal rows (A.D (T y)) y && equal rows (A.D p.2) 0

/-- Step 5. For a given vertex label check the target in the original
system, using finite coordinate lists for each support. -/
def arrow (xs : List (X →ₗ[k] k)) (zs : List (Z →ₗ[k] k)) (p q : X × Z) (b : B) : Bool :=
  let r := translate A p b
  equal xs q.1 r.1 && equal zs q.2 r.2

/-- Step 5. Check the very same label in (11.10), retaining labels even
when they give identical displacements. -/
def reident (xs : List (X →ₗ[k] k)) (zs : List (Z →ₗ[k] k)) (p q : Z × X) (b : B) : Bool :=
  let r := target A T p b
  equal zs q.1 r.1 && equal xs q.2 r.2

end SHIGURE.Ariadne.Effective
