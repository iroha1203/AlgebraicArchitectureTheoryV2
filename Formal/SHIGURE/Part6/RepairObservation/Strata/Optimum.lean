import Formal.SHIGURE.Part6.RepairObservation.Strata.Screen

/-! # The optimal query counts determined by the rank table

## Implementation notes

Use the Chapter 20 cost of deterministic histories, charging each
repeated question. The theorem of Chapter 21 on the same affine input
fiber identifies this cost with the static minimum. All fields of the
resulting profile can therefore be compared across different residue
fields without identifying their vector spaces.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Query Query.Decision

/-- The data classified by Theorem 21.12, for one permitted scope. -/
@[ext]
structure Profile (J : Type*) where
  /-- Empty, nonempty and impossible, or containing a soluble input. -/
  state : InputState
  /-- Sets of names sufficient to decide solvability. -/
  decides : Set J → Prop
  /-- Sets sufficient to return a numerical correction or failure. -/
  corrects : Set J → Prop
  /-- Optimal worst case costs, for decision and numerical correction. -/
  costs : ℕ∞ × ℕ∞

/-- Compute the profile using only the rank data in (21.10) and (21.11).
The empty question set suffices to read the two consistency tests. -/
def Profile.ofRanks {J : Type*} (r : Set J → RankData) : Profile J where
  state := (r ∅).state
  decides s := (r s).Decides
  corrects s := (r s).Corrects
  costs := (minCount fun s : Finset J => (r s).Decides,
    minCount fun s : Finset J => (r s).Corrects)

namespace Equations

variable {I N P H Ω J : Type*} {D : J → Type*}
  {k : Type*} [Field k] [Fintype N] [Fintype H]
  (E : Equations k I N P H Ω) (row : ∀ j, D j → Ω)

/-- The original questions and output relations determine all four entries. -/
def profile : Profile J where
  state := E.ranks.state
  decides s := Selects (observe (E.ask row) s) E.decision
  corrects s := Selects (observe (E.ask row) s) E.numerical
  costs := E.costs row

/-- At a soluble input both worst case costs equal the corresponding kernel
minima of Theorem 21.6, allowing arbitrary repetition in an adaptive rule. -/
theorem soluble_costs (h : E.Feasible) :
    E.costs row =
      (minCount (Correction.covers (E.question row) E.L.mulVecLin.ker E.problem.direction),
       minCount (Correction.covers (E.question row) E.L.mulVecLin.ker E.problem.B)) := by
  obtain ⟨x, hx⟩ := h
  exact Prod.ext (E.problem.decision_count (E.question row) E.shape hx)
    (E.problem.numerical_count (E.question row) E.shape hx)

/-- In every branch the two adaptive counts are exactly the minimum
cardinalities of finite sufficient sets of names. -/
theorem costs_minimum :
    E.costs row =
      (minCount fun s : Finset J => (E.profile row).decides s,
       minCount fun s : Finset J => (E.profile row).corrects s) :=
  Prod.ext (E.problem.decision_staticCount (E.question row) E.shape).symm
    (E.problem.numerical_staticCount (E.question row) E.shape).symm

/-- The same optimal counts expressed solely in terms of the rank tests. -/
theorem costs_ranks :
    E.costs row =
      (minCount fun s : Finset J => (E.bundle row s).ranks.Decides,
       minCount fun s : Finset J => (E.bundle row s).ranks.Corrects) := by
  rw [E.costs_minimum]
  exact Prod.ext
    (staticCount_eq_minCount (E.ask row) E.decision _ fun s => E.decision_test row s)
    (staticCount_eq_minCount (E.ask row) E.numerical _ fun s => E.numerical_test row s)

/-- The complete profile, including all possible sets of names, is read
off from the same eight ranks for each set. -/
theorem profile_eq :
    E.profile row = Profile.ofRanks (fun s => (E.bundle row s).ranks) :=
  Profile.ext rfl (funext fun s => propext (E.decision_test row s))
    (funext fun s => propext (E.numerical_test row s)) (E.costs_ranks row)

end Equations

end SHIGURE.RepairCharts
