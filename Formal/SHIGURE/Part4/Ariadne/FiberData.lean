import Formal.SHIGURE.Part4.Ariadne.BlocksData
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The public relation and the private kernel in (11.9)

## Implementation notes

The relation is the entire fiber of the induced linear equation.
Using a subtype here allows an empty fiber, including the case of
no public edges and an unattainable right hand side.
-/

noncomputable section
namespace SHIGURE.Ariadne.Fiber
open Blocks
open Module
universe o u v w t m
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
variable (S : System k X Z V B)

/-- The public values surviving the obstruction test in the cokernel. -/
def relation : Set Z :=
  {z | (LinearMap.range S.D).mkQ (S.F z) = (LinearMap.range S.D).mkQ S.r}

/-- The private freedom at a fixed public value. -/
abbrev internal := LinearMap.ker S.D

/-- Objects of the local representation in (11.9). -/
abbrev Point := ↥(relation S) × ↥(internal S)

/-- Original solutions with both edge components visible. -/
abbrev Solution := {p : X × Z // S.equation p = S.r}

/-- A public value is allowed exactly when the residual can be lifted. -/
theorem mem_iff (z : Z) : z ∈ relation S ↔ S.r - S.F z ∈ LinearMap.range S.D := by
  change _ = _ ↔ _
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- The residual lives in the domain of any section. -/
def residual (z : relation S) : LinearMap.range S.D :=
  ⟨S.r - S.F z.val, (mem_iff S z.val).mp z.property⟩

end SHIGURE.Ariadne.Fiber
