import Formal.SHIGURE.Part4.Ariadne.FiberGroupoid

/-! # Generating the local relation before evaluation in Theorem 11.11

## Implementation notes

P is the ambient parameter space. The constant S.r does not require
zero to be admissible. Moving the parameter term to the left gives
a single instance of (11.9) with public space Z × P. Its section,
internal kernel and vertex action are available even when no admissible
parameter exists. Admissibility can therefore be imposed last.
-/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber
universe o u v w t i
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t} {P : Type i}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  [AddCommGroup P] [Module k P]
  (S : System k X Z V B) (M : P →ₗ[k] V) (s : Blocks.Section S.D) (p : P)

/-- Use the original block maps with the affine right hand side at p. -/
def atValue : System k X Z V B := { S with r := S.r + M p }

/-- Generate the fixed system with the parameter as the last public
coordinate. Reidentifications never move this coordinate. -/
def generate : System k X (Z × P) V B where
  D := S.D
  F := S.F.coprod (-M)
  a := S.a
  c := S.c.prod 0
  r := S.r
  chain b := by
    change S.D (S.a b) + (S.F (S.c b) + -(M 0)) = 0
    rw [map_zero, neg_zero, add_zero, S.chain]

/-- The residual on the right side of the equation for private variables. -/
theorem residual_eq (z : Z) :
    (generate S M).r - (generate S M).F (z, p) =
      (atValue S M p).r - (atValue S M p).F z := by
  change S.r - (S.F z + -(M p)) = S.r + M p - S.F z
  rw [sub_add_eq_sub_sub, sub_neg_eq_add, sub_add_eq_add_sub]

/-- Theorem 11.11. Evaluation of the symbolic public relation gives
the public relation of the evaluated system, even when empty. -/
theorem relation_iff (z : Z) :
    (z, p) ∈ relation (generate S M) ↔ z ∈ relation (atValue S M p) := by
  rw [mem_iff, residual_eq, mem_iff]
  rfl

/-- The original full equation is recovered at every parameter. -/
theorem equation_iff (x : X) (z : Z) :
    (generate S M).equation (x, (z, p)) = (generate S M).r ↔
    (atValue S M p).equation (x, z) = (atValue S M p).r := by
  rw [System.equation_apply, System.equation_apply, ← eq_sub_iff_add_eq,
    residual_eq, eq_sub_iff_add_eq]
  rfl

/-- Check a primitive family at the four fixed maps and its affine
right hand side, without comparing any chosen sections. -/
theorem atValue_eq (T : System k X Z V B) (d : S.D = T.D) (f : S.F = T.F)
    (a : S.a = T.a) (c : S.c = T.c) (r : S.r + M p = T.r) : atValue S M p = T := by
  cases S
  cases T
  dsimp only at d f a c r
  cases d
  cases f
  cases a
  cases c
  cases r
  rfl

end SHIGURE.Ariadne.Symbolic
