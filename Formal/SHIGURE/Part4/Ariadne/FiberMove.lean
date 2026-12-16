import Formal.SHIGURE.Part4.Ariadne.FiberData
import Formal.SHIGURE.Part4.Ariadne.BlocksSection

/-! # Vertex displacements in Theorem 11.7, equation (11.10)

## Implementation notes

The action takes a vertex label in `B` and a chosen section explicitly.
Passing to the image of the displacement would identify distinct labels
with the same effect. Keeping the section as a parameter also allows
different sections to act on the same public relation and internal kernel.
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

/-- The chain identity gives the change in the residual of (11.9) under a vertex label. -/
theorem residual_add_public (z : Z) (b : B) :
    S.r - S.F (z + S.c b) = S.r - S.F z + S.D (S.a b) := by
  rw [map_add, sub_add_eq_sub_sub, eq_neg_of_add_eq_zero_right (S.chain b), sub_neg_eq_add]

/-- The public displacement in (11.10) preserves the relation before choosing a section. -/
theorem add_public_mem (z : relation S) (b : B) : z.val + S.c b ∈ relation S := by
  rw [mem_iff, residual_add_public]
  exact (LinearMap.range S.D).add_mem (residual S z).property ⟨S.a b, rfl⟩

/-- Removing the chosen lift of the face displacement gives the kernel term in (11.10). -/
def gamma : B →ₗ[k] ↥(internal S) :=
  (S.a - s.lift.comp (S.D.rangeRestrict.comp S.a)).codRestrict (internal S) fun b => by
    change S.D (S.a b - s.lift (S.D.rangeRestrict (S.a b))) = 0
    rw [map_sub, s.right]
    exact sub_self _

/-- Evaluate the kernel term of (11.10) in the original private edge space. -/
theorem gamma_val (b : B) :
    (gamma S s b).val = S.a b - s.lift (S.D.rangeRestrict (S.a b)) := rfl

/-- The target of the reidentification labelled by `b` in (11.10). -/
def move (p : Point S) (b : B) : Point S :=
  (⟨p.1.val + S.c b, add_public_mem S p.1 b⟩, p.2 + gamma S s b)

/-- The public coordinate of (11.10) records the correction on shared and candidate edges. -/
theorem move_fst_val (p : Point S) (b : B) :
    (move S s p b).1.val = p.1.val + S.c b := rfl

/-- The second coordinate of (11.10) translates within the internal kernel. -/
theorem move_snd (p : Point S) (b : B) :
    (move S s p b).2 = p.2 + gamma S s b := rfl

/-- The residual after (11.10) is a sum in the section's domain, ready for reconstruction. -/
theorem residual_move (p : Point S) (b : B) :
    residual S (move S s p b).1 = residual S p.1 + S.D.rangeRestrict (S.a b) :=
  Subtype.ext (residual_add_public S p.1.val b)

/-- The zero vertex label gives the identity in the action of (11.10). -/
theorem move_zero (p : Point S) : move S s p 0 = p := by
  apply Prod.ext
  · apply Subtype.ext
    rw [move_fst_val, map_zero, add_zero]
  · rw [move_snd, map_zero, add_zero]

/-- Composition in (11.10) adds the original vertex labels in traversal order. -/
theorem move_add (p : Point S) (b c : B) :
    move S s (move S s p b) c = move S s p (b + c) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [move_fst_val, move_fst_val, move_fst_val, map_add, add_assoc]
  · rw [move_snd, move_snd, move_snd, map_add, add_assoc]

end SHIGURE.Ariadne.Fiber
