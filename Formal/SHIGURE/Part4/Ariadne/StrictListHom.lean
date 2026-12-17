import Formal.SHIGURE.Part4.Ariadne.ListingLabels
import Formal.SHIGURE.Part4.Ariadne.ReplanExtend
import Mathlib.Data.Fintype.Sets

/-! # Using every label of a local chart in the strict enumeration -/

namespace SHIGURE.Ariadne.StrictList
open Blocks Effective
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B) (s : Blocks.Section A.D) [DecidableEq k]
variable (T : Y →ₗ[k] X)
  (ext : ∀ y : LinearMap.range A.D, T y.val = s.lift y)

omit [DecidableEq k] in
include ext in
/-- Step 5. The computed extension of the section acts on actual
displacements by the given lift. Thus (11.10) applies even when
the chosen effective section differs from the original elimination. -/
theorem target (a : Fiber.Point A) (b : B) :
    Effective.target A T (pair A a) b = pair A (Fiber.move A s a b) := by
  refine Prod.ext rfl ?_
  exact congrArg (fun v => a.2.val + (A.a b - v)) (ext (A.D.rangeRestrict (A.a b)))

open CategoryTheory
variable [Fintype B]
  (xs : List (X →ₗ[k] k)) (zs : List (Z →ₗ[k] k))
  (sx : ∀ x x' : X, (∀ f ∈ xs, f x = f x') → x = x')
  (sz : ∀ z z' : Z, (∀ f ∈ zs, f z = f z') → z = z')

include ext sx sz in
/-- Step 5. The accepted vertex vectors are exactly the underlying
subtype of arrows between the two points in the chart. -/
theorem test (p q : Fiber.Object A s) (b : B) :
    b ∈ Listing.labels A T xs zs (pair A p.point) (pair A q.point) ↔
      q.point = Fiber.move A s p.point b := by
  simp only [Listing.labels, Finset.mem_filter, Finset.mem_univ, true_and,
    reident_iff A T xs zs sx sz, target A s T ext, (pair_injective A).eq_iff]

/-- Step 5. Enumerate the actual arrows, preserving each vertex
label. The basis rows separate both supports and the extension
condition is supplied by Replan.computed. -/
def localArrows (p q : Fiber.Object A s)
    (ext : ∀ y : LinearMap.range A.D, T y.val = s.lift y)
    (sx : ∀ x x' : X, (∀ f ∈ xs, f x = f x') → x = x')
    (sz : ∀ z z' : Z, (∀ f ∈ zs, f z = f z') → z = z') : Fintype (p ⟶ q) :=
  Fintype.ofEquiv ↥(Listing.labels A T xs zs (pair A p.point) (pair A q.point))
    (Equiv.subtypeEquivRight (test A s T ext xs zs sx sz p q))

end SHIGURE.Ariadne.StrictList
