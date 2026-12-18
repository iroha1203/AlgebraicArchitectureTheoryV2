import Formal.SHIGURE.Part6.OccurrenceIdentity.JointTradeoff
import Formal.SHIGURE.Part6.OccurrenceIdentity.AttributeSearch

/-! # Finite optimization of the two-sort example of Theorem 17.11

## Implementation notes

Both objectives search the same signed records. The empty inspection covers only
the designated vocabulary, leaving the structural tests active. A Boolean label
describes each candidate kernel. Counting the classes with `sizes` avoids counting
the unused label of a constant map. We compare against all competitors via their
computed codes, without reducing the entire search list.
-/

namespace SHIGURE.Occurrence.JointTradeoff

/-- The sole table for the finite input of Theorem 17.11. -/
private theorem only_relation (t : Table signature) : t = .relation () := by
  cases t with
  | relation r => rfl
  | domain p => nomatch p
  | graph e =>
    cases e with
    | total f => nomatch f
    | partialOp p => nomatch p
    | quantity q => nomatch q

/-- The finite lists of Proposition 17.8 include both signs of the binary relation. -/
def enumeration : Enumeration records where
  sorts := [false, true]
  values := fun _ => [false, true]
  operations := []
  fixed := []
  requests := []
  active := [.relation ()]
  rows sign
    | .relation _ => [.cons (!sign) (.cons (!sign) .empty)]
    | .domain p | .graph (.partialOp p) => nomatch p
    | .graph (.total f) => nomatch f
    | .graph (.quantity q) => nomatch q
  mem_sorts := by intro s; cases s <;> simp
  mem_values := by intro _ x; cases x <;> simp
  mem_operations := by
    intro e
    cases e with
    | total f => nomatch f
    | partialOp p => nomatch p
    | quantity q => nomatch q
  mem_fixed := by simp [records]
  mem_requests := by simp [records]
  mem_active := fun t _ _ => List.mem_singleton.mpr (only_relation t)
  mem_rows := by
    intro b t
    rw [only_relation t]
    exact fun _ => List.mem_singleton

/-- Proposition 17.8 needs no evaluation tests for this vocabulary. -/
def inspection : Inspection vocabulary where
  check _ := none
  complete := by
    rintro _ _ (⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _⟩) <;> exact False.elim h
  correct := fun _ _ h => nomatch h

/-- Candidate for Theorem 17.11 merging just the occurrences of sort `s`. -/
def collapse (s : Bool) : Candidate (σ := signature) (fun _ => Bool) where
  family := products initial (fun t x => if t = s then false else x)
  decideRel t x y := decEq ((), if t = s then false else x) ((), if t = s then false else y)

/-- Theorem 17.11 computes the tuple (1,2) or (2,1) from the collapsed kernel. -/
theorem sizes_collapse (s t : Bool) :
    enumeration.sizes initial (collapse s) t = if t = s then 1 else 2 := by
  cases s <;> cases t <;> rfl

/-- Both candidates pass the structural and initial tests of Theorem 17.11. -/
theorem collapse_eligible (s : Bool) :
    collapse s ∈ enumeration.eligible initial inspection.decideTests := by
  apply (enumeration.mem_eligible initial inspection.decideTests _).mpr
  refine ⟨(soundProduct_iff (fun t x => if t = s then false else x)).mpr ?_, fun _ _ _ _ => rfl⟩
  cases s <;> simp

/-- Any eligible family in Theorem 17.11 needs three values in total since the
computed codes distinguish the signed rows in at least one coordinate. -/
private theorem size_bounds (c) (hc : c ∈ enumeration.eligible initial inspection.decideTests) :
    1 ≤ enumeration.sizes initial c false ∧ 1 ≤ enumeration.sizes initial c true ∧
    3 ≤ enumeration.sizes initial c false + enumeration.sizes initial c true := by
  have h := (enumeration.codes_sound initial inspection.decideTests c hc).1
  have h₀ := (enumeration.codes initial c false false).isLt
  have h₁ := (enumeration.codes initial c true false).isLt
  have two {n} {x y : Fin n} (hne : x ≠ y) : 2 ≤ n := by
    by_contra hn
    apply hne
    apply Fin.ext
    omega
  rcases (soundProduct_iff _).mp h with he | he <;> have := two he <;> omega

/-- Theorem 17.11 keeps both incomparable tuples on the same input. -/
theorem collapse_mem_minimalFamilies (s : Bool) :
    collapse s ∈ enumeration.minimalFamilies initial inspection.decideTests := by
  refine (enumeration.mem_minimalFamilies initial inspection.decideTests _).mpr
    ⟨collapse_eligible s, fun c hc => ?_⟩
  have h := size_bounds c hc
  cases s <;> simp only [lt_iff_le_not_ge, Pi.le_def, Bool.forall_bool, sizes_collapse,
    reduceCtorEq, ite_true, ite_false] <;> omega

/-- Theorem 17.11 with double cost for the first sort. Among all eligible
families, the minimizing tuple is uniquely (1,2). -/
theorem mem_cheapest_iff_sizes (c)
    (hc : c ∈ enumeration.eligible initial inspection.decideTests) :
    c ∈ enumeration.cheapest initial inspection.decideTests (fun n => 2 * n false + n true) ↔
      enumeration.sizes initial c false = 1 ∧ enumeration.sizes initial c true = 2 := by
  rw [enumeration.mem_cheapest _ _ _ le_total, and_iff_right hc]
  constructor
  · intro h
    have he := h _ (collapse_eligible false)
    change 2 * enumeration.sizes initial c false + enumeration.sizes initial c true ≤ 4 at he
    have := size_bounds c hc
    omega
  · intro h b hb
    have := size_bounds b hb
    omega

/-- The weighted search in Theorem 17.11 retains the first collapse and drops the second. -/
theorem collapse_mem_cheapest_iff (s : Bool) :
    collapse s ∈ enumeration.cheapest initial inspection.decideTests
      (fun n => 2 * n false + n true) ↔ s = false := by
  rw [mem_cheapest_iff_sizes _ (collapse_eligible s)]
  cases s <;> simp [sizes_collapse]

end SHIGURE.Occurrence.JointTradeoff
