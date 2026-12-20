import Formal.SHIGURE.Part6.OverwritePareto.Plans.Solver
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Integer
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Elimination

/-! # Prescribed edge sets and congruence observations

## Implementation notes

Theorem 21.34 over the integers. All scopes use one table of
linear or residue readings, one initial lattice, and the given
known equations. For each designation the unknowns of the new
system name just the overwritten edges. The lift of a residue
reply is computed internally by the algorithm of Theorem 21.25.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open SHIGURE.Ariadne.Overwrite SHIGURE.Overwrite.Pareto Matrix Correction.Effective LocalVisibility.Affine
universe w t r s
variable {n d m : ℕ}
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives ℤ (Fin n → ℤ) (Fin d → ℤ) W)
  {S B : Type*} [LinearOrder B] (K : S → Finset (Edge V))
  (key : Edge V ↪ B) (rows : Fin m ≃ W.F × Fin d)
  {J : Type*} [DecidableEq J] {l k : ℕ} (L : Smith.System ℤ l n k)
  (O : Rows ℤ J n) (cols : List J) (cover : ∀ j, j ∈ cols)

local notation "c" => (fun s => scalarOrder key (K s) d)
local notation "leftMat" => (fun s => D.matrixD (K s) (c s) rows)
local notation "inputMat" => (fun s => D.matrixB (K s) (Equiv.refl _) rows)
local notation "baseVec" => (fun s => D.matrixBase (K s) rows)

/-- Use integer elimination to generate and decode the overwrite plans. -/
def integerWrites : Solver O.Answer (fun s => Option (↥(K s) → Fin d → ℤ)) :=
  letI := tableOrder cols cover
  D.writtenSolver K key rows (integerSolver L leftMat inputMat baseVec O)

/-- Rejection requires compatible slopes and a failed integer test
on the matrices compiled for this scope. -/
theorem integerWrites_reject_iff (s : S) (js : List J) :
    letI := tableOrder cols cover
    D.integerWrites K key rows L O cols cover s js = none ↔
      (∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f)) ∧
        integerSolver L leftMat inputMat baseVec O s js = none := by
  letI := tableOrder cols cover
  exact D.writtenSolver_reject_iff K key rows (integerSolver L leftMat inputMat baseVec O) s js

/-- The success and failure branches are certified against the physical
operations, including on incompatible and empty input families. -/
theorem integerWrites_spec :
    Solves (fun j (v : domain L) => O.ask j v.val)
      (fun s v => D.Writes (K s) v.val) (D.integerWrites K key rows L O cols cover) := by
  letI := tableOrder cols cover
  exact D.writtenSolver_spec K key rows _ (fun v : domain L => v.val)
    (integerSolver_spec L leftMat inputMat baseVec O).changeDecidableEq

end SHIGURE.Ariadne.Network.Primitives
