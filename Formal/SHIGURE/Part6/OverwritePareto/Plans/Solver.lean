import Formal.SHIGURE.Part6.OverwritePareto.Plans.Written
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Decode
import Formal.SHIGURE.Part6.RepairObservation.Plans.Schedule

/-! # Per-scope search for common physical overwrites

## Implementation notes

Each scope prescribes its entire list of overwritten edges. Decode a
successful numerical result in the order used to sample that scope's
matrix. A prior failure of slope compatibility gives a zero-question
answer valid uniformly on all inputs, irrespective of the selected
scope and of the available observations.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open SHIGURE.Ariadne.Overwrite SHIGURE.Overwrite.Pareto Matrix
universe u w t r s
variable {R : Type u} [CommRing R] {n d m : ℕ}
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V}
  (D : Primitives R (Fin n → R) (Fin d → R) W)
  {S B : Type*} [LinearOrder B] (K : S → Finset (Edge V))
  (key : Edge V ↪ B) (rows : Fin m ≃ W.F × Fin d)
  {J : Type*} {A : J → Type*}

local notation "c" => (fun s => scalarOrder key (K s) d)
local notation "leftMat" => (fun s => D.matrixD (K s) (c s) rows)
local notation "inputMat" => (fun s => D.matrixB (K s) (Equiv.refl _) rows)
local notation "baseVec" => (fun s => D.matrixBase (K s) rows)
variable [DecidableEq R]
  (oracle : Solver A (fun s => Option (Fin ((K s).card * d) → R)))

/-- The first procedure of Theorem 21.34, returning coefficients
indexed by the precise edges on which they will be written. -/
def writtenSolver : Solver A (fun s => Option (↥(K s) → Fin d → R)) :=
  if D.checkSlopes rows then
    decoded oracle (fun s => writeOrder (K s) (c s) R)
  else fun _ => Correction.Effective.constant _ none

/-- On compatible faces, read the computed coordinates in edge order. -/
theorem writtenSolver_aligned (h : D.checkSlopes rows = true) :
    D.writtenSolver K key rows oracle =
      decoded oracle (fun s => writeOrder (K s) (c s) R) := by
  rw [writtenSolver, if_pos h]

/-- A failed slope test requires no observation and immediately
returns impossibility, in particular on the empty schedule. -/
theorem writtenSolver_mismatch (h : D.checkSlopes rows ≠ true) (s : S) (js : List J) :
    D.writtenSolver K key rows oracle s js = some (fun _ => some none) := by
  rw [writtenSolver, if_neg h]
  rfl

/-- A rejected test comes from the numerical search on compatible faces. -/
theorem writtenSolver_reject_iff (s : S) (js : List J) :
    D.writtenSolver K key rows oracle s js = none ↔
      (∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f)) ∧ oracle s js = none := by
  rw [← D.checkSlopes_iff rows]
  by_cases h : D.checkSlopes rows = true
  · rw [D.writtenSolver_aligned K key rows oracle h, decoded_none, and_iff_right h]
  · rw [D.writtenSolver_mismatch K key rows oracle h]
    simp [h]

variable [DecidableEq (Edge V)] {U : Type*} [DecidableEq J] {q : ∀ j, U → A j}

/-- Both tags of the answer implement the original laws. The matrix
coefficients here are generated from the original maps, paths and
designation. No representative input is passed to the decoder. -/
theorem writtenSolver_spec (input : U → Fin n → R)
    (ho : Solves q (fun s x =>
      (equation (leftMat s) (inputMat s) (baseVec s)).Valid (input x)) oracle) :
    Solves q (fun s x => D.Writes (K s) (input x)) (D.writtenSolver K key rows oracle) := by
  by_cases h : D.checkSlopes rows = true
  · rw [D.writtenSolver_aligned K key rows oracle h]
    exact ho.decoded (fun s => writeOrder (K s) (c s) R)
      (fun s x => D.ordered_writes (K s) (c s) rows ((D.checkSlopes_iff rows).mp h) (input x))
  · rw [writtenSolver, if_neg h]
    have hc (s : S) := Correction.Effective.decodes_constant q
      (fun x => D.Writes (K s) (input x)) none fun x =>
        (D.writes_none (K s) (input x)).mpr (D.checkSlopes_failure rows h (K s) (input x))
    exact ⟨fun s => (hc s).none_iff, fun s => (hc s).sound⟩

end SHIGURE.Ariadne.Network.Primitives

namespace SHIGURE.Overwrite.Pareto

/-- The criterion does not depend on the implementation of equality
on question names. In particular the supplied equality can be used
for the outer search even if elimination uses a derived order. -/
theorem Solves.changeDecidableEq {U J S : Type*} {A : J → Type*} {Z : S → Type*}
    {q : ∀ j, U → A j} {valid : ∀ s, U → Z s → Prop} {oracle : Solver A Z}
    {inst : DecidableEq J} (h : @Solves U J A S Z inst q valid oracle) [d : DecidableEq J] :
    Solves q valid oracle := by
  cases Subsingleton.elim inst d
  exact h

end SHIGURE.Overwrite.Pareto
