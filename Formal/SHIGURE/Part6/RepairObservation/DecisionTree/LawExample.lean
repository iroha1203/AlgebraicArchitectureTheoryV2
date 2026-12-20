import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.LawCandidates
import Formal.SHIGURE.Part6.RepairObservation.Selected.Queries

/-! # A finite model filter on the primitive selection law

Setting 21.19 using the structures of Proposition 21.16.

## Implementation notes

Here the selection law is imposed before optimizing an observation
problem. This tests the general evaluator on actual operation graphs,
bound intermediate values, and the singleton input context of a law.
In Proposition 21.16 itself the same law supplies the decision output.
-/

namespace SHIGURE.Query.DecisionTree.Selection

open Selected
variable {m : ℕ}

/-- Tables for all three sorts of the primitive structure. -/
def table (x : Input m) : PrimitiveTable (realize x) where
  values
    | .point => [()]
    | .index => List.finRange m
    | .bit => ([0, 1] : List Bit)
  equal
    | .point => inferInstanceAs (DecidableEq Unit)
    | .index => inferInstanceAs (DecidableEq (Fin m))
    | .bit => inferInstanceAs (DecidableEq Bit)
  domain p := nomatch p
  relation r := nomatch r

/-- The three lists cover their entire sorts. -/
theorem complete (x : Input m) (s) (y : (realize x).carrier s) :
    y ∈ (table x).values s := by
  cases s with
  | point =>
    change Unit at y
    cases y
    exact List.mem_singleton_self _
  | index => exact List.mem_finRange _
  | bit =>
    change Bit at y
    exact (show ∀ b : Bit, b ∈ ([0, 1] : List Bit) by decide) y

/-- Computing the law from its syntax agrees with the selected bit test. -/
theorem check_iff (x : Input m) :
    checkTheory (P := theory m) [()] table x = true ↔ x.2 x.1 = 0 := by
  exact (checkTheory_iff (P := theory m) [()] table
    (fun t => by cases t; exact List.mem_singleton_self _) complete x).trans (theory_iff x)

/-- The model filter retains a satisfying table and discards the
table with just the selected bit changed. -/
theorem filter_pair (i : Fin m) :
    candidates [base i, changedBit i] (checkTheory (P := theory m) [()] table)
      (fun _ => true) = {base i} := by
  have good : checkTheory (P := theory m) [()] table (base i) = true :=
    (check_iff _).mpr (by simp [base])
  have bad : checkTheory (P := theory m) [()] table (changedBit i) = false := by
    exact Bool.eq_false_iff.mpr fun h => one_ne_zero ((check_iff _).mp h : (1 : Bit) = 0)
  simp [candidates, good, bad]

end SHIGURE.Query.DecisionTree.Selection
