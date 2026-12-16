import Formal.SHIGURE.Part4.Ariadne.FiberData
import Formal.SHIGURE.Part4.Ariadne.BlocksSection

/-! # Recovery and coordinates in Theorem 11.7, equation (11.9)

## Implementation notes

The section lifts the residual separately at each public value. Choosing
a single solution as an affine origin would require a nonempty relation.
The two maps below keep the public value unchanged by construction, so
the same coordinates can be used to test shared and forbidden edges.
-/

noncomputable section
namespace SHIGURE.Ariadne.Fiber
open Blocks
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
variable (S : System k X Z V B) (s : Blocks.Section S.D)

/-- Recovery in (11.9) adds the chosen kernel vector to the lift of the residual. -/
def recov (p : Point S) : Solution S := by
  refine ⟨(s.lift (residual S p.1) + p.2.val, p.1.val), ?_⟩
  have h : S.D p.2.val = 0 := LinearMap.mem_ker.mp p.2.property
  rw [S.equation_apply, map_add, s.right, h, add_zero]
  exact sub_add_cancel S.r (S.F p.1.val)

/-- The local equation in (11.9) makes the private component a lift of the residual. -/
theorem solution_residual (q : Solution S) : S.D q.val.1 = S.r - S.F q.val.2 :=
  eq_sub_iff_add_eq.mpr q.property

/-- Coordinates in (11.9) subtract the section lift to recover the private freedom. -/
def coord (q : Solution S) : Point S := by
  let z : relation S :=
    ⟨q.val.2, (mem_iff S q.val.2).mpr ⟨q.val.1, solution_residual S q⟩⟩
  refine ⟨z, q.val.1 - s.lift (residual S z), ?_⟩
  apply LinearMap.mem_ker.mpr
  rw [map_sub, s.right]
  exact sub_eq_zero.mpr (solution_residual S q)

/-- Recovery preserves every public edge in (11.9), including shared edges. -/
theorem recov_public (p : Point S) : (recov S s p).val.2 = p.1.val := rfl

/-- Coordinate extraction preserves the public values used by permission tests. -/
theorem coord_public (q : Solution S) : (coord S s q).1.val = q.val.2 := rfl

/-- The first inverse identity in (11.9) recovers even the private kernel vector. -/
theorem coord_recov (p : Point S) : coord S s (recov S s p) = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change s.lift (residual S p.1) + p.2.val - s.lift (residual S p.1) = p.2.val
  rw [add_comm, add_sub_cancel_right]

/-- The second inverse identity in (11.9) recovers both original edge components. -/
theorem recov_coord (q : Solution S) : recov S s (coord S s q) = q := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  let x := s.lift (residual S (coord S s q).1)
  change x + (q.val.1 - x) = q.val.1
  rw [add_comm, sub_add_cancel]

/-- Object equivalence of Theorem 11.7 for any linear section, also for empty fibers. -/
def equivalence : Point S ≃ Solution S where
  toFun := recov S s
  invFun := coord S s
  left_inv := coord_recov S s
  right_inv := recov_coord S s

end SHIGURE.Ariadne.Fiber
