import Formal.SHIGURE.Part4.Ariadne.FiberCoordinate
import Formal.SHIGURE.Part4.Ariadne.FiberMove

/-! # Compatibility of recovery with all vertex labels in (11.10) -/

noncomputable section
namespace SHIGURE.Ariadne.Fiber
open Blocks
open Module
universe o u v w t m
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
variable (S : System k X Z V B) (s : Blocks.Section S.D)

/-- In the original space the change of section lift cancels the subtraction in γ. -/
theorem recov_move (p : Point S) (b : B) :
    (recov S s (move S s p b)).val = (recov S s p).val + (S.a b, S.c b) := by
  refine Prod.ext ?_ rfl
  change s.lift (residual S (move S s p b).1) + (p.2.val + (gamma S s b).val) =
    s.lift (residual S p.1) + p.2.val + S.a b
  rw [residual_move, map_add, gamma_val, add_add_add_comm, add_comm (s.lift (S.D.rangeRestrict (S.a b))), sub_add_cancel]

/-- The same labels give all comparisons, with no condition on the kernel of the action. -/
theorem move_iff (p q : Point S) (b : B) :
    q = move S s p b ↔ (recov S s q).val = (recov S s p).val + (S.a b, S.c b) := by
  rw [← recov_move]
  exact ⟨fun h => congrArg (fun z => (recov S s z).val) h,
    fun h => (equivalence S s).injective (Subtype.ext h)⟩

end SHIGURE.Ariadne.Fiber
