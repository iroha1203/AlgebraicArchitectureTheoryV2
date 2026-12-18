import Formal.SHIGURE.Part6.ObservationRevision.Candidates
import Mathlib.Algebra.Group.Int.Defs

/-! # The three integer readings of Example 19.13

## Implementation notes

The fixed background relates three nullary quantities by ordinary
integer subtraction. The question is the closed formula equating
the first two quantities. The records only prescribe individual
values, so removing the background really removes the dependency.
-/

namespace SHIGURE.Observation.DifferenceRecords
open Candidates

/-- Three primitive quantities in a single integer sort. -/
abbrev sig : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Fin 3
  totalArity := Empty.elim
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := fun _ => ⟨[], ()⟩

/-- There are no further slots or parameters. -/
abbrev frame : Frame sig := ⟨fun _ => ℤ, Set.univ, Empty, Empty.elim⟩

/-- Read ξ, η and ω in order. -/
def coord (w : World frame) (i : Fin 3) : ℤ := w.quantity i .empty

/-- Interpret all three readings. -/
def world (x : Fin 3 → ℤ) : World frame where
  total := fun i => nomatch i
  relation := fun i => nomatch i
  partialOp := fun i => nomatch i
  quantity i _ := x i
  slot := fun i => nomatch i

/-- The arithmetic relation used in the background. -/
def difference (x : Fin 3 → ℤ) : Prop := x 2 = x 0 - x 1

/-- All candidates prescribe zero. The relation itself is trusted. -/
def data : Candidates frame (Fin 3) where
  trusted := ⟨{w | difference (coord w)}, ∅⟩
  entry i := .output (.quantity i) .empty (.known 0)

/-- One closed term for each quantity. -/
def reading (i : Fin 3) : Term sig [] () := .app (.quantity i) (@Term.argsNil sig [])

/-- The specified formula of Example 19.13. -/
def question (w : World frame) : Prop :=
  (Formula.termEq (reading 0) (reading 1)).Holds w.model .empty

/-- Evaluating the equality recovers the intended integer test. -/
theorem question_iff (w) : question w ↔ coord w 0 = coord w 1 := by
  have he (i : Fin 3) (y : ℤ) :
      (reading i).Evaluates w.model .empty y ↔ coord w i = y :=
    (Term.evaluates_app_at (.quantity i) (@Term.argsNil sig []) w.model .empty .empty
      (fun j => nomatch j) y).trans (w.model.graph_quantity_iff i .empty y)
  simp only [question, Formula.holds_termEq, Term.mem_eval_iff, he]
  simp [eq_comm]

/-- Exact coordinate characterization of the selected presentations. -/
theorem mem_iff (S : Set (Fin 3)) (w) :
    w ∈ (data.select S).Comp ↔ difference (coord w) ∧ ∀ i ∈ S, coord w i = 0 := by
  rw [Candidates.mem_select, Presentation.mem_comp]
  have he (i) : Entry.Matches w (data.entry i) ↔ coord w i = 0 :=
    w.model.graph_quantity_iff i .empty (0 : ℤ)
  simp only [he]
  exact and_congr_left' ⟨fun h => h.1, fun h => ⟨h, fun _ he => he.elim⟩⟩

/-- The zero readings satisfy all the candidates simultaneously. -/
theorem consistent : (data.select Set.univ).Comp.Nonempty :=
  ⟨world 0, (mem_iff _ _).mpr ⟨rfl, fun _ _ => rfl⟩⟩

/-- The difference alone suffices. -/
theorem omega_support : data.Supports question true {2} := by
  apply (data.supports_iff _ _ _).mpr
  refine ⟨consistent.mono (data.adds (Set.subset_univ _)).subset, fun w hw => ?_⟩
  obtain ⟨hd, hz⟩ := (mem_iff _ _).mp hw
  exact (question_iff w).mpr (sub_eq_zero.mp (hd.symm.trans (hz 2 rfl)))

/-- A zero ξ alone leaves η free. -/
theorem xi_insufficient : ¬ data.Supports question true {0} := by
  intro h
  let x : Fin 3 → ℤ := fun i => if i = 0 then 0 else if i = 1 then 1 else -1
  have hw : world x ∈ (data.select {0}).Comp := (mem_iff _ _).mpr
    ⟨rfl, by rintro i (rfl : i = 0); rfl⟩
  exact (by decide : (0 : ℤ) ≠ 1)
    ((question_iff _).mp (((data.supports_iff _ _ _).mp h).2 _ hw))

end SHIGURE.Observation.DifferenceRecords
