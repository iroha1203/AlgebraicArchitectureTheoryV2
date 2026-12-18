import Formal.SHIGURE.Part6.OccurrenceIdentity.ConflictSearch
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteCandidates
import Formal.SHIGURE.Part6.OccurrenceIdentity.QuotientRecords

/-! # Testing structural conditions in Proposition 17.8

## Implementation notes

The candidate already consists of setoids, so only requests and pairs of
positive graph rows need testing for closure. A nested search keeps both
source rows without constructing all instances of the equivalence rules.
For the remaining tests we give the candidate's pairs to the conflict search
of Proposition 17.3. Saturating the requests here would miss collisions
introduced by a coarser candidate.
-/

namespace SHIGURE.Occurrence

universe u
variable {σ : Signature.{u}} {E : σ.SortType → Type u} {P : System (σ := σ) E}

/-- Proposition 17.8 uses the coordinate list of Proposition 17.3 to compare
typed inputs, including inputs to nullary operations. -/
def Candidate.decideRelated (c : Candidate (σ := σ) E) {Γ : List σ.SortType}
    (x y : Assignment E Γ) : Decidable (Related c.family x y) :=
  letI := c.decideRel
  decidable_of_iff _ (coordinates_related c.family x y)

namespace Enumeration

/-- Data identifying a failed test of the first condition in Definition 17.4. -/
inductive StructuralFailure {σ : Signature.{u}} (E : σ.SortType → Type u) where
  /-- A requested pair lying in distinct classes. -/
  | request (a : Pair (σ := σ) E)
  /-- Two positive rows of one operation violating (17.1). -/
  | output (e : Operation σ) (x y : Assignment E (Table.graph e).context)
  /-- A collision of fixed values or signed rows as in Theorem 17.2. -/
  | conflict (k : Conflict (σ := σ) E)

variable (I : Enumeration P) (c : Candidate (σ := σ) E)

/-- Enumerate the candidate relation for the conflict search in Proposition 17.3. -/
private def candidatePairs : List (Pair (σ := σ) E) :=
  letI := c.decideRel
  I.sorts.flatMap fun s => (I.values s).flatMap fun x =>
    ((I.values s).filter fun y => decide ((c.family s).r x y)).map fun y => ⟨s, x, y⟩

/-- The finite list used by the conflict search represents the whole candidate. -/
private theorem mem_candidatePairs (s) (x y : E s) :
    ⟨s, x, y⟩ ∈ I.candidatePairs c ↔ (c.family s).r x y := by
  letI := c.decideRel
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
    cases he
    exact of_decide_eq_true (List.mem_filter.mp hb).2
  · intro h
    exact List.mem_flatMap.mpr ⟨s, I.mem_sorts s, List.mem_flatMap.mpr ⟨x, I.mem_values s x,
      List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨I.mem_values s y, decide_eq_true h⟩, rfl⟩⟩⟩

/-- Test the positive records of each operation for a counterexample to (17.1). -/
private def outputFailure : Option (StructuralFailure (σ := σ) E) :=
  letI := c.decideRel
  I.operations.findSome? fun e =>
    let rows := I.rows true (.graph e)
    rows.findSome? fun x => rows.findSome? fun y =>
      letI := c.decideRelated x.tail y.tail
      if Related c.family x.tail y.tail ∧ ¬ (c.family e.arity.output).r x.head y.head
      then some (.output e x y) else none

/-- Exhaustion of the nested row search is equivalent to equation (17.1). -/
private theorem outputFailure_none_iff :
    I.outputFailure c = none ↔ P.Functional c.family := by
  simp only [outputFailure, List.findSome?_eq_none_iff, I.mem_operations, I.mem_rows,
    true_implies, ite_eq_right_iff, reduceCtorEq, imp_false, not_and, not_not]
  exact ⟨fun h e x y hx hy => h e x hx y hy, fun h e x hx y hy => h e x y hx hy⟩

variable [DecidableEq σ.SortType] [∀ s, DecidableEq (E s)]

/-- Proposition 17.8, first violation of the structural conditions in Definition 17.4.
The equality tests on sorts and occurrences are those of Proposition 17.3. -/
def structuralFailure : Option (StructuralFailure (σ := σ) E) :=
  letI := c.decideRel
  (I.requests.find? fun a => decide (¬ (c.family a.1).r a.2.1 a.2.2)).map .request <|>
    (I.outputFailure c <|> (I.findConflict (I.candidatePairs c)).map .conflict)

/-- Proposition 17.8, all four checks pass exactly for families satisfying
the first condition of Definition 17.4 on the actual quotient records. -/
theorem structuralFailure_none_iff :
    I.structuralFailure c = none ↔
      P.Extends c.family ∧ P.Functional c.family ∧ P.Separated c.family := by
  simp only [structuralFailure, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq,
    not_not, I.outputFailure_none_iff c, I.findConflict_none_iff _ _ (I.mem_candidatePairs c),
    P.separated_iff_compatible]
  refine and_congr ?_ Iff.rfl
  constructor
  · exact fun h s x y hxy => h ⟨s, x, y⟩ ((I.mem_requests s x y).mpr hxy)
  · rintro h ⟨s, x, y⟩ ha
    exact h s x y ((I.mem_requests s x y).mp ha)

/-- Proposition 17.8, each recorded failure gives the original data and the
precise comparisons refuting the corresponding structural condition. -/
theorem structuralFailure_some {f : StructuralFailure (σ := σ) E}
    (h : I.structuralFailure c = some f) :
    match f with
    | .request a => P.request a.1 a.2.1 a.2.2 ∧ ¬ (c.family a.1).r a.2.1 a.2.2
    | .output e x y => x ∈ P.rows true (.graph e) ∧ y ∈ P.rows true (.graph e) ∧
        Related c.family x.tail y.tail ∧ ¬ (c.family e.arity.output).r x.head y.head
    | .conflict k => k.Genuine P ∧ ∀ a ∈ k.pairs, (c.family a.1).r a.2.1 a.2.2 := by
  simp only [structuralFailure, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨a, ha, rfl⟩ | ⟨_, ho | ⟨_, k, hk, rfl⟩⟩
  · exact ⟨(I.mem_requests _ _ _).mp (List.mem_of_find?_eq_some ha),
      by simpa only [decide_eq_true_eq] using List.find?_some ha⟩
  · unfold outputFailure at ho
    obtain ⟨e, _, he⟩ := List.exists_of_findSome?_eq_some ho
    obtain ⟨x, hx, hxy⟩ := List.exists_of_findSome?_eq_some he
    obtain ⟨y, hy, hf⟩ := List.exists_of_findSome?_eq_some hxy
    split at hf
    · rename_i hbad
      cases hf
      exact ⟨(I.mem_rows _ _ _).mp hx, (I.mem_rows _ _ _).mp hy, hbad⟩
    · contradiction
  · obtain ⟨hg, hp⟩ := I.findConflict_sound _ hk
    exact ⟨hg, fun a ha => (I.mem_candidatePairs c _ _ _).mp (hp a ha)⟩

end Enumeration
end SHIGURE.Occurrence
