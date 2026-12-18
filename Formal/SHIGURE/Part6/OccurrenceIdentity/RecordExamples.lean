import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteRecords
import Formal.SHIGURE.Part6.OccurrenceIdentity.QuotientRecords

/-! # Signed graph examples for §17.1

## Implementation notes

Use three occurrences so that the request identifying `a` with `b` leaves `c` distinct.
The positive rows `a ↦ a` and `b ↦ c` force `a` and `c` together by (17.1).
Only then does the negative row `c ↦ a` conflict with the first positive row.
A two-element carrier would already collapse under the initial request.
The row lists serve both as records and as finite input for Proposition 17.3.
-/

namespace SHIGURE.Occurrence.RecordExamples

/-- One sort and a single total unary operation for Definition 17.1. -/
abbrev sig : Signature where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity := fun _ => ⟨[()], ()⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- A three-element carrier with computable equality for Proposition 17.3. -/
abbrev carrier (_ : sig.SortType) := Option Bool

/-- The first input, also the first recorded output. -/
def a : carrier () := none

/-- The second input in the example of Theorem 17.2. -/
def b : carrier () := some false

/-- The output at the second input and the input of the negative row. -/
def c : carrier () := some true

/-- The sole graph table of the signature. -/
def graph : Table sig := .graph (.total ())

/-- Row for `x ↦ y` in the output-first convention of Definition 17.1. -/
def row (x y : carrier ()) : Assignment carrier graph.context :=
  .cons y (.cons x .empty)

/-- Moving the second input to `a` gives the two-output counterexample to (17.1). -/
def rows (second : carrier ()) (sign : Bool) :
    (t : Table sig) → List (Assignment carrier t.context)
  | .graph (.total _) => if sign then [row a a, row second c] else [row c a]
  | .graph (.partialOp p) | .domain p => nomatch p
  | .graph (.quantity q) => nomatch q
  | .relation r => nomatch r

/-- The signed records of Definition 17.1, with a switch for the single request. -/
def records (merge : Bool) (second : carrier () := b) : System (σ := sig) carrier where
  fixed := ∅
  request := fun _ x y => merge = true ∧ x = a ∧ y = b
  rows := fun sign t x => x ∈ rows second sign t
  output_domain := fun p => nomatch p

/-- The unary operation exhausts the operation enumeration of Proposition 17.3. -/
private theorem only_operation (e : Operation sig) : e = .total () := by
  cases e with
  | total f => rfl
  | partialOp p => nomatch p
  | quantity q => nomatch q

/-- Every signed record belongs to the same table in this signature. -/
private theorem only_table (t : Table sig) : t = graph := by
  cases t with
  | graph e => exact congrArg Table.graph (only_operation e)
  | relation r => nomatch r
  | domain p => nomatch p

/-- Complete finite data for Proposition 17.3 with and without the request. -/
def enumeration (merge : Bool) : Enumeration (records merge) where
  sorts := [()]
  values := fun _ => [a, b, c]
  operations := [.total ()]
  fixed := []
  requests := if merge then [⟨(), a, b⟩] else []
  active := [graph]
  rows := rows b
  mem_sorts := fun _ => List.mem_cons_self
  mem_values := by
    rintro _ (_ | (_ | _)) <;> simp [a, b, c]
  mem_operations := fun e => List.mem_singleton.mpr (only_operation e)
  mem_fixed := by simp [records]
  mem_requests := by
    rintro _ x y
    cases merge <;> simp [records]
  mem_active := fun t _ _ => List.mem_singleton.mpr (only_table t)
  mem_rows := fun _ _ _ => Iff.rfl

/-- Equality is the candidate identification before the request of Definition 17.1. -/
def equality (s : sig.SortType) : Setoid (carrier s) := ⟨Eq, eq_equivalence⟩

/-- The requested partition has classes `{a,b}` and `{c}` before applying (17.1). -/
def partition (s : sig.SortType) : Setoid (carrier s) where
  r x y := (x == c) = (y == c)
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Theorem 17.2 example. Equality omits the request, which the partition includes. -/
theorem request_test :
    ¬ (records true).Extends equality ∧ (records true).Extends partition := by
  constructor
  · intro h
    exact (show a ≠ b by decide) (h () a b ⟨rfl, rfl, rfl⟩)
  · rintro _ _ _ ⟨_, rfl, rfl⟩
    rfl

/-- With distinct inputs the two positive rows satisfy (17.1) for equality. -/
theorem functional_equality (merge : Bool) : (records merge).Functional equality := by
  intro e
  rw [only_operation e]
  intro x y hx hy h
  change x ∈ [row a a, row b c] at hx
  change y ∈ [row a a, row b c] at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · cases (show a = b from h .here)
  · cases (show b = a from h .here)
  · rfl

/-- Two recorded outputs at `a` refute (17.1) for equality even without a request. -/
theorem not_functional_equality : ¬ (records false a).Functional equality := by
  intro h
  exact (show a ≠ c by decide) (h (.total ()) (row a a) (row a c)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ _ => rfl))

/-- The partition satisfying the request still separates the two signs of Theorem 17.2. -/
theorem compatible_partition : (records true).Compatible partition := by
  refine ⟨fun _ h => False.elim h, ?_⟩
  intro t
  rw [only_table t]
  intro x y hx hy
  change x ∈ [row a a, row b c] at hx
  change y ∈ [row c a] at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  subst y
  rcases hx with rfl | rfl <;> exact fun h => Bool.false_ne_true (h (.there .here))

/-- Without a request, the equality upper bound gives both tests of Theorem 17.2. -/
theorem compatible_without_request : (records false).Compatible (records false).closure := by
  have he : (records false).Extends equality := fun _ _ _ h => Bool.noConfusion h.1
  refine ⟨fun _ h => False.elim h, fun t x y hx hy h => ?_⟩
  apply compatible_partition.2 t x y hx hy
  intro s i
  have e : x i = y i := (records false).closure_le equality he (functional_equality false) s (h i)
  rw [e]
  exact (partition s).refl _

/-- Applying (17.1) to the request forces the output pair used in the conflict. -/
theorem outputs_related : ((records true).closure ()).r a c := by
  apply (records true).closure_functional (.total ()) (row a a) (row b c)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  intro s i
  cases i with
  | here => exact (records true).closure_extends () a b ⟨rfl, rfl, rfl⟩
  | there j => nomatch j

/-- The partition separates the given records but fails (17.1). -/
theorem not_functional_partition : ¬ (records true).Functional partition := by
  intro hf
  exact Bool.false_ne_true
    ((records true).closure_le partition request_test.2 hf () outputs_related)

/-- Theorem 17.2 example. The pair of opposite signs coalesces only after (17.1). -/
theorem signed_rows_test :
    ¬ Related partition (row a a) (row c a) ∧
    Related (records true).closure (row a a) (row c a) := by
  refine ⟨fun h => Bool.false_ne_true (h (.there .here)), ?_⟩
  intro s i
  cases i with
  | here => exact ((records true).closure ()).refl a
  | there j =>
    cases j with
    | here => exact outputs_related
    | there k => nomatch k

/-- Theorem 17.2 detects a graph conflict with no fixed sorts. -/
theorem incompatible_with_request : ¬ (records true).Compatible (records true).closure :=
  fun h => h.2 graph (row a a) (row c a) List.mem_cons_self List.mem_cons_self signed_rows_test.2

/-- Both outcomes of Theorem 17.2 on the quotient images of the same signed rows. -/
theorem separated_test :
    (records false).Separated (records false).closure ∧
    ¬ (records true).Separated (records true).closure :=
  ⟨((records false).separated_iff_compatible _).mpr compatible_without_request,
    fun h => incompatible_with_request (((records true).separated_iff_compatible _).mp h)⟩

end SHIGURE.Occurrence.RecordExamples
