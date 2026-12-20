import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Adaptive
import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Cost
import Mathlib.Algebra.Field.ZMod

/-! # Examples of finite enumeration

## Implementation notes

The one-dimensional equation over the two-element field from Section
21.5 separates a constant decision from variable numerical answers.
Other cases test a genuine feasibility change, a constant insoluble
system and an empty known fiber. All evaluations use the finite
coordinate algorithm with its table-generated decision procedures.
-/

namespace SHIGURE.Query.Enumeration.Examples

open Decision

/-- The field table is complete. -/
theorem scalars : ∀ a : ZMod 2, a ∈ [0, 1] := by decide

/-- The single question occurs twice in the input list. -/
theorem columns : ∀ j : Unit, j ∈ [(), ()] := by decide

/-- A scalar equation `dh = b + av` with known `0 = s` and query `qv`. -/
def line (d b a s q : ZMod 2) : Coordinates (ZMod 2) Unit 1 1 1 1 where
  D := Matrix.of fun _ _ => d
  B := Matrix.of fun _ _ => a
  b := fun _ => b
  L := 0
  s := fun _ => s
  Q := Matrix.of fun _ _ => q

/-- Execute a generated procedure with its actual schedule length. -/
def evaluate {U Z : Type*} (a : ZMod 2) :
    Result U (fun _ : Unit => ZMod 2) Z → Option (ℕ × Option Z)
  | .inl _ => none
  | .inr (js, r) => some (js.length, execute r (fun _ => a) [] js.length)

/-- Keep the input coordinates of a counterexample, when one is returned. -/
def collision (M : Coordinates (ZMod 2) Unit 1 1 1 1) {Z : Type*} :
    Result M.family (fun _ : Unit => ZMod 2) Z → Option (ZMod 2 × ZMod 2)
  | .inl (x, y) => some (x.val 0, y.val 0)
  | .inr _ => none

/-- The single-column search tries the empty set first. -/
theorem try_sets : orders [(), ()] = [[], [()]] := by
  apply List.mergeSort_of_pairwise
  decide

/-- Evaluation rule for a single duplicated column. The permutation
proof for sorting can be discharged before concrete kernel evaluations. -/
theorem solve_one {U Z : Type*} {A : Unit → Type*} [∀ j, DecidableEq (A j)]
    (q : ∀ j, U → A j) (valid : U → Z → Prop) [∀ x, DecidablePred (valid x)]
    {us : List U} {zs : List Z} (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs) :
    solve q valid columns rows all =
      match failure q valid us zs [].toFinset with
      | none => .inr ([], procedure q valid us zs [])
      | some _ => match failure q valid us zs [()].toFinset with
        | none => .inr ([()], procedure q valid us zs [()])
        | some x => .inl (x, refute q valid us [()].toFinset x) := by
  have full : [(), ()].toFinset = [()].toFinset := by decide
  cases e : failure q valid us zs [].toFinset with
  | none =>
    apply solve_of_first
    rw [first, try_sets, List.find?_cons, e]
    rfl
  | some x =>
    cases f : failure q valid us zs [()].toFinset with
    | none =>
      apply solve_of_first
      simp only [first, try_sets, List.find?_cons, e, f]
      rfl
    | some y =>
      have no : first q valid [(), ()] us zs = none := by
        simp only [first, try_sets, List.find?_cons, e, f]
        rfl
      have eq := solve_of_failure columns rows all no (x := y) (by rw [full, f])
      rw [full] at eq
      exact eq

/-- For `h = v`, the decision is true without asking anything. -/
theorem always_soluble :
    evaluate 0 ((line 1 0 1 0 0).decision scalars columns) = some (0, some true) := by
  simp only [Coordinates.decision, decisionPlan, planFor, tree, solve_one]
  decide +kernel

/-- For the same equation, an uninformative observation leaves a real
pair of inputs with incompatible numerical answers. -/
theorem no_common_correction :
    let M := line 1 0 1 0 0
    collision M (M.numerical scalars columns) = some (0, 1) := by
  simp only [Coordinates.numerical, numericalPlan, planFor, tree, solve_one]
  decide +kernel

/-- The identity observation suffices for the one-coordinate correction,
and the repeated table entry is read only once. -/
theorem computed_correction :
    evaluate 1 ((line 1 0 1 0 1).numerical scalars columns) =
      some (1, some (some (fun _ => 1))) := by
  simp only [Coordinates.numerical, numericalPlan, planFor, tree, solve_one]
  decide +kernel

/-- Feasibility of `0 = v` changes with the unknown input. -/
theorem no_common_decision :
    let M := line 0 0 1 0 0
    collision M (M.decision scalars columns) = some (0, 1) := by
  simp only [Coordinates.decision, decisionPlan, planFor, tree, solve_one]
  decide +kernel

/-- The identity query enables both truth values for that same equation. -/
theorem computed_decision :
    let M := line 0 0 1 0 1
    evaluate 0 (M.decision scalars columns) = some (1, some true) ∧
      evaluate 1 (M.decision scalars columns) = some (1, some false) := by
  simp only [Coordinates.decision, decisionPlan, planFor, tree, solve_one]
  decide +kernel

/-- With the zero differential and right hand side zero every correction
is explicitly listed, and the failure output is absent. -/
theorem all_corrections :
    let M := line 0 0 0 0 1
    let x : M.family := ⟨fun _ => 0, by
      change (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)).mulVec (fun _ => 0) = fun _ => 0
      decide +kernel⟩
    M.replies [0, 1] scalars x = [some (fun _ => 0), some (fun _ => 1)] := by
  decide +kernel

/-- The known equation `0 = 1` yields an empty problem, which the
algorithm distinguishes from an impossible repair on actual inputs. -/
theorem empty_input :
    (line 1 0 1 1 0).status [0, 1] = .empty ∧
      evaluate 0 ((line 1 0 1 1 0).decision scalars columns) = some (0, some false) :=
  ⟨rfl, rfl⟩

/-- If known information is consistent but `0 = 1` is required for
the correction, the numerical output is failure without queries. -/
theorem impossible_input :
    (line 0 1 0 0 1).status [0, 1] = .insoluble ∧
      evaluate 0 ((line 0 1 0 0 1).numerical scalars columns) = some (0, some none) :=
  ⟨rfl, rfl⟩

/-- The same zero-query procedure is certified for one relation and
fails for another, even when both have a constant valid answer. -/
theorem stop_pair :
    let q : Unit → Bool → Bool := fun _ => id
    Certified (A := fun _ => Bool) q (fun _ z => z = true) (.inr ([], stop true)) ∧
      ¬ Certified (A := fun _ => Bool) q (fun _ z => z = false) (.inr ([], stop true)) := by
  refine ⟨certified_stop _ true (fun _ => rfl), fun c => ?_⟩
  have h := (c.positive rfl).1
  exact (Ne.symm Bool.false_ne_true) (h.valid_of_runs (x := true) (js := []) (z := true) (.stop rfl))

/-- Agreement on a zero-valued query admits a negative certificate
for the identity output but excludes one for the constant output. -/
theorem obstruction_pair :
    let q : Unit → Bool → Bool := fun _ _ => false
    Certified (A := fun _ => Bool) q (fun x z => x = z) (.inl (false, true)) ∧
      ¬ Certified (A := fun _ => Bool) q (fun _ z => z = true) (.inl (false, true)) := by
  refine ⟨certified_pair (fun _ => rfl) ?_, fun c => (c.negative rfl).2.1 ⟨true, rfl, rfl⟩⟩
  exact fun ⟨z, hf, ht⟩ => Bool.false_ne_true (hf.trans ht.symm)

/-- The counts computed from the coordinate table agree with the
unrestricted adaptive optima, even for a failing numerical search. -/
theorem actual_optima :
    let M := line 1 0 1 0 0
    adaptiveCount M.oracle (fun v => M.system.Decision v.val) = 0 ∧
      adaptiveCount M.oracle (fun v => M.system.Valid v.val) = ⊤ := by
  intro M
  rw [← M.decision_adaptive scalars columns, ← M.numerical_adaptive scalars columns]
  simp only [Coordinates.decision, Coordinates.numerical, decisionPlan, numericalPlan,
    planFor, tree, solve_one]
  exact ⟨rfl, rfl⟩

/-- Constant replies conceal the unknown bit. -/
def blind : ∀ _ : Unit, Bool → Bool := fun _ _ => false

/-- This constructor answers true for every schedule. -/
def yes : Decoder (fun _ : Unit => Bool) Bool := fun _ => some (fun _ => some true)

/-- This constructor rejects every schedule. -/
def never : Decoder (fun _ : Unit => Bool) Bool := fun _ => none

/-- Positive and negative tests for the decoder soundness requirement.
Both relations allow a constant output. -/
theorem decoder_pair :
    Decodes (A := fun _ => Bool) blind (fun _ z => z = true) yes ∧
      ¬ Decodes (A := fun _ => Bool) blind (fun _ z => z = false) yes := by
  constructor
  · constructor
    · intro js
      refine iff_of_false (by simp [yes]) (fun bad => bad ?_)
      exact (selects_iff_common _ _).mpr fun _ => ⟨true, fun _ _ => rfl⟩
    · intro js d e x
      cases e
      exact ⟨true, rfl, rfl⟩
  · intro h
    obtain ⟨z, out, hz⟩ := h.sound [] (fun _ => some true) rfl false
    exact (Ne.symm Bool.false_ne_true) ((Option.some.inj out).trans hz)

/-- Rejecting the identity output is complete for the blind question,
but rejecting a constant reply violates completeness. -/
theorem rejection_pair :
    Decodes (A := fun _ => Bool) blind (fun x z => x = z) never ∧
      ¬ Decodes (A := fun _ => Bool) blind (fun _ z => z = true) never := by
  constructor
  · constructor
    · intro js
      refine iff_of_true rfl (fun sel => ?_)
      obtain ⟨z, good⟩ := (selects_iff_common _ _).mp sel false
      exact Bool.false_ne_true ((good false rfl).trans
        (good true (observe_eq_iff.mpr fun _ _ => rfl)).symm)
    · intro js d e
      cases e
  · intro h
    exact (h.none_iff []).mp rfl ((selects_iff_common _ _).mpr
      fun _ => ⟨true, fun _ _ => rfl⟩)

/-- The executable compiler needs neither a table of unknown inputs nor
their validity predicate. It distinguishes the two constructors. -/
theorem generated_pair :
    generate yes [(), ()] = some ([], plan [] (fun _ => some true)) ∧
      generate never [(), ()] = none := by
  simp only [generate, schedule, try_sets]
  exact ⟨rfl, rfl⟩

end SHIGURE.Query.Enumeration.Examples
