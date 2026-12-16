import Formal.SHIGURE.Part4.Ariadne.FiberCoordinate

/-! # The difference of two lifts in Theorem 11.7

## Implementation notes

The difference takes values in the internal kernel, so the coordinate
change is an equality of points in (11.9). Working only with the ambient
private cochain would lose the membership proof needed by the action.
The equivalence common to both encodings cancels before any computation
with the two sections.
-/

noncomputable section
namespace SHIGURE.Ariadne.Recode
open Blocks Fiber
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  (S : System k X Z V B) (s s' : Blocks.Section S.D)

/-- The two right inverses in (11.9) differ by a linear map into the kernel. -/
def sectionDifference : LinearMap.range S.D →ₗ[k] ↥(internal S) :=
  (s.lift - s'.lift).codRestrict (internal S) fun y => by
    change S.D (s.lift y - s'.lift y) = 0
    rw [map_sub, s.right, s'.right, sub_self]

/-- Evaluate the displacement of Theorem 11.7 in the private cochain space. -/
theorem sectionDifference_val (y : LinearMap.range S.D) :
    (sectionDifference S s s' y).val = s.lift y - s'.lift y := rfl

/-- In the two instances of `Fiber.encode`, the same splitting of actual
repairs precedes the two choices of coordinates in (11.9). -/
theorem shift_point {A : Type*} (e : A ≃ Fiber.Solution S) (p : Point S) :
    (e.trans (Fiber.equivalence S s').symm) ((e.trans (Fiber.equivalence S s).symm).symm p) =
      (p.1, p.2 + sectionDifference S s s' (residual S p.1)) := by
  change coord S s' (e (e.symm (recov S s p))) = _
  rw [e.apply_symm_apply]
  refine Prod.ext rfl (Subtype.ext ?_)
  change s.lift (residual S p.1) + p.2.val - s'.lift (residual S p.1) =
    p.2.val + (sectionDifference S s s' (residual S p.1)).val
  rw [sectionDifference_val, add_comm _ p.2.val, add_sub_assoc]

end SHIGURE.Ariadne.Recode
