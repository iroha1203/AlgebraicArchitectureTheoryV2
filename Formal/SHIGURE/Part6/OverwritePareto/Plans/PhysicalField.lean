import Formal.SHIGURE.Part6.OverwritePareto.Plans.Solver
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Field
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Elimination
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Field

/-! # Prescribed edge sets over effective fields

## Implementation notes

The first input class of Theorem 21.34 from a common primitive
network. The scope labels prescribe whole sets, including the
empty set. We build the orders used in the kernel tests from the
query table. The inputs supply the original face and query data.
Neither the matrices of (21.19) nor any solvability test is assumed.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open SHIGURE.Ariadne.Overwrite SHIGURE.Overwrite.Pareto Matrix Correction.Effective LocalVisibility.Affine
universe u w t r s
variable {R : Type u} [Field R] {n d m : ℕ}
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R (Fin n → R) (Fin d → R) W)
  {S B : Type*} [LinearOrder B] (K : S → Finset (Edge V))
  (key : Edge V ↪ B) (rows : Fin m ≃ W.F × Fin d)
  {J : Type*} [DecidableEq J] {l k : ℕ} (L : Smith.System R l n k)
  (A : Matrix J (Fin n) R) (cols : List J) (cover : ∀ j, j ∈ cols)
  (zero : ∀ x : R, Decidable (x = 0))

local notation "c" => (fun s => scalarOrder key (K s) d)
local notation "leftMat" => (fun s => D.matrixD (K s) (c s) rows)
local notation "inputMat" => (fun s => D.matrixB (K s) (Equiv.refl _) rows)
local notation "baseVec" => (fun s => D.matrixBase (K s) rows)

/-- Generate physical answers for the schedules at every field scope. -/
def fieldWrites : Solver (fun _ : J => R) (fun s => Option (↥(K s) → Fin d → R)) :=
  letI := eqOfZeroTest zero
  letI := tableOrder cols cover
  D.writtenSolver K key rows (fieldSolver L leftMat inputMat baseVec A)

/-- Rejection requires matching linear parts and a failed test on
the matrices of the designated edges. -/
theorem fieldWrites_reject_iff (s : S) (js : List J) :
    letI := eqOfZeroTest zero
    letI := tableOrder cols cover
    D.fieldWrites K key rows L A cols cover zero s js = none ↔
      (∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f)) ∧
        fieldSolver L leftMat inputMat baseVec A s js = none := by
  letI := eqOfZeroTest zero
  letI := tableOrder cols cover
  exact D.writtenSolver_reject_iff K key rows (fieldSolver L leftMat inputMat baseVec A) s js

/-- On any finite table of linear questions, the physical output is
valid on each realized history, and the rejection test is exact. -/
theorem fieldWrites_spec :
    Solves (Correction.ask (domain L) (probes A))
      (fun s v => D.Writes (K s) v.val) (D.fieldWrites K key rows L A cols cover zero) := by
  letI := eqOfZeroTest zero
  letI := tableOrder cols cover
  exact D.writtenSolver_spec K key rows _ (fun v : domain L => v.val)
    (fieldSolver_spec L leftMat inputMat baseVec A).changeDecidableEq

end SHIGURE.Ariadne.Network.Primitives
