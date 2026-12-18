import Formal.SHIGURE.Part6.OccurrenceIdentity.CompleteRecords
import Formal.SHIGURE.Part3.QuotientsSymmetry.QuotientRepairs

/-! # The unary specialization of Theorem 17.6

## Implementation notes

Only states are occurrences here. The observation takes values in a fixed set
outside the signature, so the two-sort presentation of Chapter 9 would add an
unnecessary carrier. Total domains contribute the constant true reading.
Allowing a family of total unary operations gives the words of Definition 9.1.
For a single operation these are precisely its natural-number iterates.
-/

namespace SHIGURE.Occurrence.Unary

open QuotientsSymmetry

universe u

/-- The one-sort signature of §17.2, with names for total unary operations. -/
abbrev signature (E : Type u) : Signature.{u} where
  SortType := PUnit
  Total := E
  Partial := PEmpty
  Quantity := PEmpty
  Rel := PEmpty
  totalArity := fun _ => ⟨[PUnit.unit], PUnit.unit⟩
  partialArity := fun p => nomatch p
  quantityArity := fun q => nomatch q
  relInputs := fun r => nomatch r

variable {E O : Type u} (A : UnarySystem E O) (R : A.State → A.State → Prop)

/-- Interpret every operation of Definition 9.1 on the state carrier. -/
abbrev model : Structure (signature E) where
  carrier := fun _ => A.State
  total := fun e x => A.operation e x.head
  relation := fun r => nomatch r
  partialDomain := fun p => nomatch p
  partialValue := fun p => nomatch p
  quantity := fun q => nomatch q

/-- The two forms of basic readings in §17.2, indexed by their actual result types. -/
inductive Basic : (Z : Type u) → (A.State → Part Z) → Prop
  /-- The external observation of Definition 9.1. -/
  | observe : Basic O (fun x => Part.some (A.observe x))
  /-- Membership of an input in a total domain. -/
  | domain (e : E) : Basic _ (fun _ => truth.{u} True)

/-- Setting 17.5 with exactly the requests of Definition 9.4. -/
def data : Complete (model A) where
  fixed := ∅
  quantity_fixed := fun q => nomatch q
  request := fun _ => R
  extra := fun _ => Basic A

/-- Precomposing a basic reading with any word is permitted by Setting 17.5. -/
theorem generated_word {Z f} (h : Basic A Z f) (w : List E) :
    Generated (data A R) PUnit.unit Z (fun x => f (A.word w x)) := by
  induction w with
  | nil => exact .extra h
  | cons e w ih =>
    have hg := Generated.substOp (.total e) (.first .empty) ih
    simpa only [Structure.applyOp, Part.bind_some, UnarySystem.word_cons] using hg

/-- Every substitution into a unary context adds one letter to its word. -/
theorem generated_iff {s Z f} :
    Generated (data A R) s Z f ↔
      ∃ (w : List E) (g : A.State → Part Z), Basic A Z g ∧ f = fun x => g (A.word w x) := by
  constructor
  · intro h
    induction h with
    | domain p => nomatch p
    | relation r => nomatch r
    | quantity q => nomatch q
    | fixed h => exact False.elim h
    | extra h => exact ⟨[], _, h, rfl⟩
    | substOp e h _ ih =>
      cases e with
      | partialOp p => nomatch p
      | quantity q => nomatch q
      | total e =>
        obtain ⟨w, g, hg, rfl⟩ := ih
        refine ⟨e :: w, g, hg, ?_⟩
        cases h with
        | first => exact funext fun _ => Part.bind_some _ _
        | later _ rest => nomatch rest
  · rintro ⟨w, g, hg, rfl⟩
    exact generated_word A R hg w

/-- The upper endpoint of (17.3) is the future observation relation (9.1). -/
theorem agreement_eq (s) :
    (data A R).vocabulary.agreement s = (observationCongruence A).toSetoid := by
  apply Setoid.ext
  intro x y
  rw [(data A R).agreement_iff]
  constructor
  · intro h w
    exact Part.some_injective (h _ _ (generated_word A R .observe w))
  · intro h Z f hf
    obtain ⟨w, g, hg, rfl⟩ := (generated_iff A R).mp hf
    cases hg with
    | observe => exact congrArg Part.some (h w)
    | domain => rfl

/-- The one-operation words in the example after Theorem 17.6 are powers of `T`. -/
theorem word_eq_iterate (B : UnarySystem PUnit O) (w : List PUnit) (x : B.State) :
    B.word w x = (B.operation PUnit.unit)^[w.length] x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact ih (B.operation e x)

/-- For one total operation, (17.2) tests exactly the readings `o ∘ T^n`. -/
theorem agreement_iff_iterate (B : UnarySystem PUnit O) (S : B.State → B.State → Prop)
    (x y : B.State) :
    ((data B S).vocabulary.agreement PUnit.unit).r x y ↔
      ∀ n : ℕ, B.observe ((B.operation PUnit.unit)^[n] x) =
        B.observe ((B.operation PUnit.unit)^[n] y) := by
  rw [agreement_eq]
  change observationCongruence B x y ↔ _
  rw [observationCongruence_iff]
  constructor
  · intro h n
    simpa only [word_eq_iterate, List.length_replicate] using h (List.replicate n PUnit.unit)
  · intro h w
    rw [word_eq_iterate, word_eq_iterate]
    exact h _

/-- Functionality (17.1) of the actual graphs is primitive stability in Definition 9.1. -/
theorem functional_iff (θ : Setoid A.State) :
    (data A R).system.Functional (fun _ => θ) ↔
      ∀ e ⦃x y⦄, θ.r x y → θ.r (A.operation e x) (A.operation e y) := by
  constructor
  · intro h e x y hxy
    apply h (.total e) (.cons (A.operation e x) (.cons x .empty))
      (.cons (A.operation e y) (.cons y .empty))
      ⟨rfl, Part.mem_some _⟩ ⟨rfl, Part.mem_some _⟩
    intro s i
    cases i with
    | here => exact hxy
    | there i => nomatch i
  · intro h e x y hx hy hxy
    cases e with
    | partialOp p => nomatch p
    | quantity q => nomatch q
    | total e =>
      rw [← ((model A).graph_total_iff e _ _).mp hx.2,
        ← ((model A).graph_total_iff e _ _).mp hy.2]
      exact h e (hxy .here)

/-- The lower endpoint of (17.3) is exactly the generated operation congruence of §9.1. -/
theorem closure_eq (s) :
    (data A R).system.closure s = (generated A R).toSetoid := by
  cases s
  let P := (data A R).system
  apply le_antisymm
  · intro x y h
    exact P.closure_le (fun _ => (generated A R).toSetoid)
      (fun _ => requirement_le_generated A R)
      ((functional_iff A R _).mpr (generated A R).stable) _ h
  · let θ : OperationCongruence A := ⟨P.closure PUnit.unit,
      (functional_iff A R _).mp P.closure_functional⟩
    exact (generated_le_iff A R θ).mpr (P.closure_extends PUnit.unit)

/-- Condition (17.4) is precisely the existence criterion for Chapter 9 quotient repairs. -/
theorem quotientRepair_nonempty_iff_bounds :
    Nonempty (QuotientRepair A R) ↔
      ∀ s, (data A R).system.closure s ≤ (data A R).vocabulary.agreement s := by
  rw [quotientRepair_nonempty_iff]
  simp only [closure_eq, agreement_eq]
  exact ⟨fun h _ => h, fun h => h PUnit.unit⟩

end SHIGURE.Occurrence.Unary
