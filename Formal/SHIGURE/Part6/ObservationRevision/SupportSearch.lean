import Formal.SHIGURE.Part6.ObservationRevision.Candidates
import Formal.SHIGURE.Part6.ObservationRevision.MinimalSearch
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Enumerating and pricing supports (Proposition 19.12)

## Implementation notes

Each support decision includes consistency by Candidates.supports_iff.
Only finite selections are tested. All minimality results compare with
arbitrary subsets through Enumeration.represents. Zero costs are allowed
because minimization takes place after removing redundant selections.
-/

namespace SHIGURE.Observation.Candidates
universe u v w
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v}
  (D : Candidates F ι) (p : World F → Prop) (v : Bool)

/-- A decision for each finite selection, without requiring joint consistency. -/
abbrev Test := (s : Finset ι) → Decidable (D.Supports p v s)

/-- Under the hypotheses of Proposition 19.12 only evaluate on a nonempty fiber. -/
def testOfDecisions
    (check : ∀ s : Finset ι, Decidable (D.select s).Comp.Nonempty)
    (evaluate : ∀ s : Finset ι, (D.select s).Comp.Nonempty →
      Decidable (value (D.select s).Comp p = some (target v))) : D.Test p v :=
  fun s => match check s with
  | .isTrue h => evaluate s h
  | .isFalse h => isFalse fun hs => h ((D.supports_iff p v _).mp hs).1

variable [DecidableEq ι] (e : Enumeration ι) (test : D.Test p v)

/-- All minimal provenance supports. -/
def supports : List (Finset ι) := e.minimals (P := D.Supports p v) test

/-- Exhaustiveness and soundness for all selections. -/
theorem mem_supports (s : Finset ι) :
    s ∈ D.supports p v e test ↔ Minimal (D.Supports p v) (s : Set ι) :=
  e.mem_minimals (P := D.Supports p v) test s

/-- An index list with repetitions still lists each minimal support just once. -/
theorem supports_nodup : (D.supports p v e test).Nodup :=
  e.nodup_minimals (P := D.Supports p v) test

variable {W : Type w} [AddCommMonoid W] [LinearOrder W] (c : ι → W)

/-- Return one cheapest inclusion-minimal support, if there is one. -/
def optimize : Option (Finset ι) :=
  e.cheapest (P := D.Supports p v) test (fun s => ∑ i ∈ s, c i)

/-- Failure means that no selection suffices. -/
theorem optimize_none_iff : D.optimize p v e test c = none ↔ ∀ S, ¬ D.Supports p v S :=
  e.cheapest_none_iff (P := D.Supports p v) test _

/-- Nonnegative prices let us compare with all supports, including nonminimal ones. -/
theorem optimize_some [IsOrderedAddMonoid W] (hc : ∀ i, 0 ≤ c i) {s}
    (h : D.optimize p v e test c = some s) :
    Minimal (D.Supports p v) (s : Set ι) ∧
      ∀ t : Finset ι, D.Supports p v t → ∑ i ∈ s, c i ≤ ∑ i ∈ t, c i :=
  e.cheapest_some (P := D.Supports p v) test (fun s => ∑ i ∈ s, c i)
    (fun _ _ hst => Finset.sum_le_sum_of_subset_of_nonneg hst (fun i _ _ => hc i)) h

end SHIGURE.Observation.Candidates
