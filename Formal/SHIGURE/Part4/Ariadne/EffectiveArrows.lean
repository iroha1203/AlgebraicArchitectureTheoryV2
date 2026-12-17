import Formal.SHIGURE.Part4.Ariadne.EffectiveCriterion
import Formal.SHIGURE.Part4.Ariadne.FiberGroupoid

/-! # Testing vertex labels in the effective version of Theorem 11.7 -/

namespace SHIGURE.Ariadne.Effective
open Blocks
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B) (T : Y →ₗ[k] X)
variable [DecidableEq k]
  (xs : List (X →ₗ[k] k)) (zs : List (Z →ₗ[k] k))
  (sx : ∀ x x' : X, (∀ a ∈ xs, a x = a x') → x = x')
  (sz : ∀ z z' : Z, (∀ a ∈ zs, a z = a z') → z = z')

include sx sz in
/-- Step 5 of Theorem 11.7. Test a primitive comparison on both supports.
Finite separating rows are supplied by their two bases. -/
theorem arrow_iff (p q : X × Z) (b : B) :
    arrow A xs zs p q b = true ↔ q = translate A p b := by
  simp only [arrow, Bool.and_eq_true, equal_iff xs sx, equal_iff zs sz, Prod.ext_iff]

include sx sz in
/-- Step 5 of Theorem 11.7. For any computed transformation, checking
the two components detects precisely the computed target of (11.10). -/
theorem reident_iff (p q : Z × X) (b : B) :
    reident A T xs zs p q b = true ↔ q = target A T p b := by
  simp only [reident, Bool.and_eq_true, equal_iff xs sx, equal_iff zs sz, Prod.ext_iff]

/-- Read the two vectors of (11.9) without their membership proofs. -/
def pair (p : Fiber.Point A) : Z × X := (p.1.val, p.2.val)

omit [DecidableEq k] in
/-- Membership proofs for the relation and kernel in step 1 do not
affect the identity of the computed point. -/
theorem pair_injective : Function.Injective (pair A) :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

end SHIGURE.Ariadne.Effective
