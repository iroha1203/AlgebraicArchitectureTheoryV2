import Formal.SHIGURE.Part7.ChangePathsCosts.FiniteGraphOptimization

/-! # Width, resources, and loops in finite instances of Theorem E.5

## Implementation notes

The same two-state input tests admissibility, reachability, and the
generation of optimal paths of unbounded length. We add a third state
to give a detour of strictly smaller cost but greater peak. Keeping
these reductions here isolates the search algorithm from the choice
of concrete enumerations used to check it.
-/

namespace SHIGURE.FiniteGraphOptimization.Labels

open Quiver

section TwoStates

/-- A two-state instance of Theorem E.5 with two arrows for each endpoint pair. -/
local instance twoStateQuiver : Quiver (Fin 2) := ⟨fun _ _ => Fin 2⟩

/-- Both parallel changes are enumerated at each pair of states. -/
local instance twoStateArrows (s t : Fin 2) : FinEnum (s ⟶ t) :=
  inferInstanceAs (FinEnum (Fin 2))

/-- Give an arrow of the example its endpoints, keeping the parallel index. -/
def parallel (s t i : Fin 2) : s ⟶ t := i

/-- The second parallel arrow has greater width and a positive surcharge.
The first loop has cost zero at each state. -/
def twoStates : Labels (Fin 2) where
  resource s := s.val + 1
  width {_ _} e := e.val + 1
  fee {s t} e := if e.val = 0 then if s = t then 0 else 1 else 2

/-- The first transition is feasible and the parallel transition is too wide.
The terminal state contributes to the peak. -/
theorem two_states_width_peak :
    twoStates.widthMax (parallel 0 1 0).toPath ≤ 1 ∧
    ¬ twoStates.widthMax (parallel 0 1 1).toPath ≤ 1 ∧
    twoStates.peak (parallel 0 1 0).toPath = 2 := by
  decide

/-- The resource limit and the width limit each independently prevent a crossing. -/
theorem two_states_distance :
    twoStates.distance 0 1 1 2 = some 1 ∧
    twoStates.distance 0 1 1 1 = none ∧ twoStates.solve 0 1 0 = none := by
  decide +kernel

/-- The retained graph includes a zero-cost loop and discards a costlier
parallel edge even when both widths are permitted. -/
theorem two_states_kept :
    parallel 1 1 0 ∈ twoStates.kept 0 1 2 2 1 1 1 ∧
    parallel 0 1 1 ∉ twoStates.kept 0 1 2 2 1 0 1 := by
  decide +kernel

/-- Theorem E.5's zero-cost cycles already occur in this two-state graph.
The parameter counts traversals of the final loop. -/
def crossingWithLoops : ℕ → Path (0 : Fin 2) 1
  | 0 => (parallel 0 1 0).toPath
  | n + 1 => (crossingWithLoops n).cons (parallel 1 1 0)

/-- Coincident endpoints in Theorem E.5 allow the empty word even at width
zero, while a threshold below the endpoint resource excludes that word too. -/
theorem two_states_empty_word :
    twoStates.result 1 1 0 = some (2, 0, Path.nil) ∧
    twoStates.distance 1 1 0 1 = none := by
  decide +kernel

/-- Every further loop adds one letter and leaves all three measurements unchanged. -/
private theorem crossingWithLoops_values (n : ℕ) :
    (crossingWithLoops n).length = n + 1 ∧
    twoStates.widthMax (crossingWithLoops n) = 1 ∧
    twoStates.peak (crossingWithLoops n) = 2 ∧
    twoStates.cost (crossingWithLoops n) = 1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    obtain ⟨hl, hw, hr, hc⟩ := ih
    rw [crossingWithLoops, Path.length_cons, widthMax_cons, peak_cons, cost_cons,
      hl, hw, hr, hc, show twoStates.fee (parallel 1 1 0) = 0 from rfl, add_zero]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem E.5 on the two-state input. All repetition counts occur in the
computed generator. The other width-admissible parallel change is rejected. -/
theorem two_states_all_repetitions (n : ℕ) :
    (crossingWithLoops n).length = n + 1 ∧
    (∃ r : Path (twoStates.vertex 0 1 2 2 1 (s := 0) (by decide))
        (twoStates.vertex 0 1 2 2 1 (s := 1) (by decide)),
      (twoStates.inclusion 0 1 2 2 1).mapPath r = crossingWithLoops n) ∧
    ¬ ∃ r : Path (twoStates.vertex 0 1 2 2 1 (s := 0) (by decide))
        (twoStates.vertex 0 1 2 2 1 (s := 1) (by decide)),
      (twoStates.inclusion 0 1 2 2 1).mapPath r = (parallel 0 1 1).toPath := by
  have hd : twoStates.distance 0 1 2 2 = some 1 := by decide +kernel
  obtain ⟨hl, hw, hr, hc⟩ := crossingWithLoops_values n
  refine ⟨hl, ?_, ?_⟩
  · rw [twoStates.generated_iff hd]
    exact ⟨hw.le.trans (by decide), hr.le, hc⟩
  · rw [twoStates.generated_iff hd]
    decide +kernel

end TwoStates

section ThreeStates

/-- A three-state instance of Theorem E.5 with one arrow for each endpoint pair. -/
local instance threeStateQuiver : Quiver (Fin 3) := ⟨fun _ _ => Unit⟩

/-- In the detour example each ordered pair has one arrow. -/
local instance threeStateArrows (s t : Fin 3) : FinEnum (s ⟶ t) :=
  inferInstanceAs (FinEnum Unit)

/-- The edge that avoids the expensive intermediate state. -/
def direct : (0 : Fin 3) ⟶ (2 : Fin 3) := ()

/-- The middle state consumes three units. Only the direct crossing has a fee. -/
def threeStates : Labels (Fin 3) where
  resource s := if s = 1 then 3 else 1
  width {_ _} _ := 1
  fee {s t} _ := if s = 0 ∧ t = 2 then ⟨mkRat 1 2, by decide +kernel⟩ else 0

/-- A free detour exists at peak three but the two-pass optimum takes the
direct edge at peak one. This separates the two objectives of Theorem E.5. -/
theorem three_states_peak_before_cost :
    threeStates.distance 0 2 1 3 = some 0 ∧
    threeStates.result 0 2 1 = some (1, ⟨mkRat 1 2, by decide +kernel⟩, direct.toPath) := by
  decide +kernel

end ThreeStates

end SHIGURE.FiniteGraphOptimization.Labels
