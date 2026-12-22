import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathCharges
import Formal.SHIGURE.Part7.ChangePathsCosts.TimedStoredPaths
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # Two change times on an actual six-bag tree (Theorem E.6)

## Implementation notes

The six vertices form a path. The outer two bags contain the endpoints and
their identifications. Each middle bag contains one incident vertex, the
step and the chosen incidence map. We place each fee at the source of its
step. This keeps the two witnesses at the middle time distinct and gives an
example with an actual separator at each tree edge. Direct enumeration is
used to prove the result, never as an input to the local minimization.
-/

namespace SHIGURE.TimedPaths.Clock.SixBags

open SimpleGraph SHIGURE.Observation SHIGURE.TreeOptimization
  SHIGURE.FiniteDetermination.Search.Executions

/-- The three states, two steps, four incidences and two fixed identifications. -/
abbrev Key := Slot 2 Bool

/-- Use the path on six vertices as the decomposition tree. -/
abbrev chain := SimpleGraph.pathGraph 6

/-- Neighboring vertices can be checked directly by their indices. -/
def decG : DecidableRel chain.Adj :=
  fun _ _ => decidable_of_iff _ pathGraph_adj.symm

attribute [local instance] decG

/-- The six local scopes from the initial to the final fixed identification. -/
def bags : Fin 6 → Finset Key
  | 0 => {Slot.vertex 0, Slot.pin false}
  | 1 => {Slot.vertex 0, Slot.step 0, Slot.src 0}
  | 2 => {Slot.vertex 1, Slot.step 0, Slot.tgt 0}
  | 3 => {Slot.vertex 1, Slot.step 1, Slot.src 1}
  | 4 => {Slot.vertex 2, Slot.step 1, Slot.tgt 1}
  | 5 => {Slot.vertex 2, Slot.pin true}

/-- The connected path has exactly five edges. -/
theorem tree : chain.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨pathGraph_connected 5, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  decide

/-- Two different bags sharing a key must be adjacent. -/
theorem adjacent : ∀ i j : Fin 6, ∀ k : Key, k ∈ bags i → k ∈ bags j →
    i = j ∨ chain.Adj i j := by decide

/-- Each key occurs, and its occurrences induce a connected graph. -/
theorem covers (k : Key) : (chain.induce {t | k ∈ bags t}).Connected := by
  have h : ∀ a : Key, ∃ i : Fin 6, a ∈ bags i := by decide
  obtain ⟨i, hi⟩ := h k
  letI : Nonempty {t | k ∈ bags t} := ⟨⟨i, hi⟩⟩
  constructor
  intro x y
  rcases adjacent x y k x.property y.property with he | he
  · rw [Subtype.ext he]
  · exact SimpleGraph.Adj.reachable (show (chain.induce {t | k ∈ bags t}).Adj x y from he)

/-- There are no further conditions beyond the domain checks and fixed endpoints. -/
abbrev Index := Alphabet.Factor 2 Bool Empty Bool

/-- Each incidence, fixed identification and local fee has one assigned bag. -/
def site : Index → Fin 6
  | .inl i => if i = 0 then 1 else 3
  | .inr (.inl i) => if i = 0 then 2 else 4
  | .inr (.inr (.inl k)) => if k then 5 else 0
  | .inr (.inr (.inr (.inl e))) => nomatch e
  | .inr (.inr (.inr (.inr p))) => if p.1 = 0 then 1 else 3

/-- The empty family of additional tests leaves the primitive conditions intact. -/
def additional : Empty → TreeOptimization.Term (Native.Variables step tests unitCatalogue
    unitCatalogue unitCatalogue (endpoints false true) (n := 2)) := fun e => nomatch e

/-- All entries inspected by a test or a fee are in its assigned bag. -/
theorem fits (f : Bool) : ∀ d,
    ((Native.alphabet step tests unitCatalogue unitCatalogue unitCatalogue).terms
      (Native.src step tests) (Native.tgt step tests) (endpoints false true) (pos 2)
        additional (fees f) d).support ⊆ bags (site d) := by
  rintro (i|i|k|d|⟨i, k⟩)
  · fin_cases i <;> exact Finset.Subset.refl _
  · fin_cases i <;> exact Finset.Subset.refl _
  · cases k <;> exact Finset.Subset.refl _
  · cases d
  · fin_cases i <;>
      exact Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

/-- Compute optimal paths from the two fixed endpoints and the six local bags. -/
def run (surcharge : Bool) (r : Fin 6) : Value × Multiset Timed :=
  Native.runTree step tests unitCatalogue unitCatalogue unitCatalogue (pos 2)
    (endpoints false true) additional (fees surcharge) tree r bags covers site (fits surcharge)

/-- The result has the same finite minimum at every root, with or without the extra fee. -/
theorem minimum_eq (f : Bool) (r : Fin 6) : (run f r).1 = ↑(1 / 2 : ℚ≥0) := by
  rw [← Clock.minimum f]
  exact Native.runTree_value step tests unitCatalogue unitCatalogue unitCatalogue (pos 2)
    (endpoints false true) additional (fees f) tree r bags covers site (fits f)
      pins accept (fun _ _ _ => ⟨fun _ => trivial, fun _ e => nomatch e⟩)

/-- All and only the executions with no charge at the intermediate state survive. -/
theorem mem_run_iff (f : Bool) (r : Fin 6) (x : Timed) :
    x ∈ (run f r).2 ↔ (f && bit (x.vertex 1)) = false := by
  rw [← winner_iff f x]
  exact Native.mem_runTree_iff_optimal step tests unitCatalogue unitCatalogue unitCatalogue
    (pos 2) (endpoints false true) additional (fees f) tree r bags covers site (fits f)
    pins accept (fun _ _ _ => ⟨fun _ => trivial, fun _ e => nomatch e⟩) x

/-- The two incomparable executions tie. The second price excludes exactly the
execution that changes early, regardless of the chosen root. -/
theorem two_times (r : Fin 6) :
    walk false ∈ (run false r).2 ∧ walk true ∈ (run false r).2 ∧
    walk false ∈ (run true r).2 ∧ walk true ∉ (run true r).2 := by
  have h (f b : Bool) : walk b ∈ (run f r).2 ↔ walk b ∈ (best f).2 :=
    (mem_run_iff f r (walk b)).trans (winner_iff f (walk b)).symm
  exact (and_congr (h false false) (and_congr (h false true)
    (and_congr (h true false) (not_congr (h true true))))).mpr both_times

end SHIGURE.TimedPaths.Clock.SixBags
