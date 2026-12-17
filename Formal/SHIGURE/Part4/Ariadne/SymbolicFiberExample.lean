import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberInsert
import Formal.SHIGURE.Part4.Ariadne.FiberTest

/-! # Value updates on the two fixed loops in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber ReferenceExample
universe o
variable (k : Type o) [Field k]

/-- Use the whole relative face space as ambient coordinates.
Both differentials are computed before the comparison is read. -/
theorem frozen_eval (a : k) :
    atValue (frozenSystem k 0) LinearMap.id (frozenSystem k a).r = frozenSystem k a := by
  refine atValue_eq _ _ _ _ rfl rfl rfl rfl ?_
  rw [(frozen_target k 0).mpr rfl, zero_add]
  rfl

/-- The same generated relation has a nonempty fiber at the identity
comparison and an empty fiber at every nonidentity comparison. -/
theorem frozen_fiber (a : k) :
    (∃ z, (z, (frozenSystem k a).r) ∈ relation (generate (frozenSystem k 0) LinearMap.id)) ↔
    a = 0 := by
  simp_rw [relation_iff, frozen_eval]
  exact frozen_iff k a

end SHIGURE.Ariadne.Symbolic
