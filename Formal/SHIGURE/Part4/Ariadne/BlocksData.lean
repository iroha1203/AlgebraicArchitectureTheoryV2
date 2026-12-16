import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Field.Defs

/-! # The local block equations of Theorem 11.7

## Implementation notes

The spaces are the two supports, the relative face space and the
relative vertex space. Packaging the four linear maps allows the
same elimination to be used on single members and intermediate
regions. Their relation is the original complex identity expressed
in these coordinates.
-/

noncomputable section
namespace SHIGURE.Ariadne.Blocks
open Module
universe o u v w t m
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]

/-- The two linear equations before eliminating internal edges in (11.9). -/
structure System (k : Type o) [Field k]
    (X : Type u) (Z : Type v) (V : Type w) (B : Type t)
    [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
    [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B] where
  /-- Differential of private corrections. -/
  D : X →ₗ[k] V
  /-- Differential of public corrections. -/
  F : Z →ₗ[k] V
  /-- The internal part of a vertex displacement. -/
  a : B →ₗ[k] X
  /-- The visible part of a vertex displacement. -/
  c : B →ₗ[k] Z
  /-- Negative of the local defect. -/
  r : V
  /-- The two displacements cancel after applying the face differential. -/
  chain : ∀ b, D (a b) + F (c b) = 0

/-- The complete equation on the pair of edge supports. -/
def System.equation (S : System k X Z V B) : X × Z →ₗ[k] V := S.D.coprod S.F

/-- Evaluation computes the sum of the two contributions. -/
theorem System.equation_apply (S : System k X Z V B) (x : X) (z : Z) :
    S.equation (x, z) = S.D x + S.F z := rfl

end SHIGURE.Ariadne.Blocks
