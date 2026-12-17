import Formal.SHIGURE.Part4.Ariadne.EffectiveCheck
import Formal.SHIGURE.Part4.Ariadne.FiberData
import Formal.SHIGURE.Part4.Ariadne.EliminateImage

/-! # Exact recognition of primitive solutions and coordinates in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Effective
open Blocks
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B) (T : Y →ₗ[k] X)
variable [DecidableEq k] (rows : List (Y →ₗ[k] k))
  (sep : ∀ y y' : Y, (∀ a ∈ rows, a y = a y') → y = y')

include sep in
/-- Theorem 11.7, step 5. A separating list of scalar coordinates from
a finite basis suffices for all equality tests used by the algorithm. -/
theorem equal_iff (y y' : Y) : equal rows y y' = true ↔ y = y' := by
  simp only [equal, List.all_eq_true, decide_eq_true_eq]
  exact ⟨sep _ _, fun h a _ => congrArg a h⟩

include sep in
/-- The original equation in step 1 is tested by computing both
contributions on each of the finitely many rows supplied for step 5. -/
theorem primitive_iff (p : X × Z) :
    primitive A rows p = true ↔ A.equation p = A.r :=
  equal_iff rows sep _ _

variable (cols : List X) (span : Submodule.span k {x | x ∈ cols} = ⊤)

include sep span in
/-- Theorem 11.7, step 5. With the one computed transformation the
finite checks cut out exactly the product of (possibly empty) public
relation and internal kernel in (11.9). -/
theorem valid_iff (p : Z × X) :
    valid A (prepare A cols rows) rows p = true ↔
      p.1 ∈ Fiber.relation A ∧ p.2 ∈ Fiber.internal A := by
  simp only [valid, Bool.and_eq_true, equal_iff rows sep]
  rw [Fiber.mem_iff, Eliminate.image_iff A.D cols rows span sep]
  rfl

end SHIGURE.Ariadne.Effective
