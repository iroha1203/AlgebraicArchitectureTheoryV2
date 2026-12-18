import Formal.SHIGURE.Part6.OccurrenceIdentity.CompleteRecords
import Mathlib.Data.Setoid.Basic

/-! # A context comparing outputs in two other sorts (Definition 17.4)

## Implementation notes

The input sort `none` has one occurrence `x`. The output sorts `some false`
and `some true` each have two occurrences. A symbol is a pair of bits giving
its target and constant value. The Chapter 1 structure supplies both the
positive graph records and the operations lifted to the quotient.

The sole context asks whether `f₀(x) = f₁(x) ∧ g₀(x) = g₁(x)`. Descending the
original truth value by constancy would always give a false answer. Definition
17.4 requires evaluating both equalities again on the quotient outputs.
-/

namespace SHIGURE.Occurrence.OutputEquality

/-- Two pairs of parallel unary total operations with distinct target sorts. -/
abbrev sig : Signature where
  SortType := Option Bool
  Total := Bool × Bool
  Partial := Empty
  Rel := Empty
  Quantity := Empty
  totalArity := fun i => ⟨[none], some i.1⟩
  partialArity := Empty.elim
  relInputs := Empty.elim
  quantityArity := Empty.elim

/-- Interpret `fᵢ(x) = i` and `gᵢ(x) = i` in their respective carriers. -/
abbrev model : Structure sig where
  carrier := fun
    | none => Unit
    | some _ => Bool
  total := fun i _ => i.2
  relation := fun r => nomatch r
  partialDomain := fun p => nomatch p
  partialValue := fun p => nomatch p
  quantity := fun q => nomatch q

/-- Use the four positive graphs with no requests or fixed sorts in Definition 17.4. -/
def data : Complete model where
  fixed := ∅
  quantity_fixed := fun q => nomatch q
  request := fun _ _ _ => False
  extra := fun _ _ _ => False

/-- Each constant operation induces a function for every family of setoids. -/
def quotientOp (θ : ∀ s, Setoid (model.carrier s)) (i : sig.Total) :
    Quotient (θ none) → Quotient (θ (some i.1)) :=
  Quotient.lift (fun x => Quotient.mk (θ (some i.1)) (model.total i (.cons x .empty)))
    (fun _ _ _ => rfl)

/-- Use the same formula on occurrences and on their classes in Definition 17.4. -/
def bothEqual {T U : Type} (f : Bool → T) (g : Bool → U) : Part (ULift.{0} Prop) :=
  truth (f false = f true ∧ g false = g true)

/-- The prescribed evaluation compares each pair of outputs in its own quotient. -/
def quotientRead (θ : ∀ s, Setoid (model.carrier s)) (x : Quotient (θ none)) :
    Part (ULift.{0} Prop) :=
  bothEqual (T := Quotient (θ (some false))) (U := Quotient (θ (some true)))
    (fun i => quotientOp θ (false, i) x) (fun i => quotientOp θ (true, i) x)

/-- The reading of Definition 17.4 includes the formula's quotient evaluation. -/
def equality : Reading model.carrier none where
  Result := ULift.{0} Prop
  read := fun x => bothEqual (fun i => model.total (false, i) (.cons x .empty))
    (fun i => model.total (true, i) (.cons x .empty))
  prescribed := fun θ => some (quotientRead θ)

/-- Only the input sort carries a reading. No full subsets are designated. -/
def vocabulary : Vocabulary (σ := sig) model.carrier where
  subsets := fun _ => ∅
  uses
    | none => {equality}
    | some _ => ∅

/-- Condition 1 of Definition 17.4 holds for every family since each symbol
has constant output and the system has only positive graph records. -/
theorem structural (θ : ∀ s, Setoid (model.carrier s)) :
    data.system.Extends θ ∧ data.system.Functional θ ∧ data.system.Separated θ := by
  refine ⟨fun _ _ _ h => False.elim h, ?_, (data.system.separated_iff_compatible θ).mpr
    ⟨fun _ h => False.elim h, ?_⟩⟩
  · intro e x y hx hy _
    cases e with
    | partialOp p => nomatch p
    | quantity q => nomatch q
    | total i =>
      have ha : i.2 = x.head := (model.graph_total_iff i x.tail x.head).mp hx.2
      have hb : i.2 = y.head := (model.graph_total_iff i y.tail y.head).mp hy.2
      rw [← ha, ← hb]
  · intro t x y _ hy _
    cases t with
    | domain p => nomatch p
    | relation r => nomatch r
    | graph e => exact Bool.false_ne_true hy.1

/-- In either output sort, the equality in the quotient tests precisely whether
the setoid identifies its two occurrences. -/
theorem quotient_equality_iff (θ : ∀ s, Setoid (model.carrier s)) (k : Bool)
    (x : model.carrier none) :
    quotientOp θ (k, false) (Quotient.mk (θ none) x) =
      quotientOp θ (k, true) (Quotient.mk (θ none) x) ↔ (θ (some k)).r false true :=
  ⟨Quotient.exact, Quotient.sound⟩

/-- Condition 3 of Definition 17.4 fails exactly when both equalities become true. -/
theorem descends_iff (θ : ∀ s, Setoid (model.carrier s)) :
    equality.Descends θ ↔ ¬ ((θ (some false)).r false true ∧ (θ (some true)).r false true) := by
  have h₀ : ¬ (false = true ∧ false = true) := fun h => Bool.false_ne_true h.1
  constructor
  · rintro ⟨f, hf, h⟩ ⟨ht, hu⟩
    have he := h ()
    rw [← hf _ rfl] at he
    apply h₀
    exact ((truth_eq_iff _ _).mp he).mpr
      ⟨(quotient_equality_iff θ false ()).mpr ht, (quotient_equality_iff θ true ()).mpr hu⟩
  · intro h
    refine ⟨quotientRead θ, fun _ hg => (Option.some.inj hg).symm, ?_⟩
    intro x
    apply (truth_eq_iff _ _).mpr
    exact iff_of_false h₀ fun e => h
      ⟨(quotient_equality_iff θ false x).mp e.1, (quotient_equality_iff θ true x).mp e.2⟩

/-- Definition 17.4 for this vocabulary depends jointly on both output relations. -/
theorem sound_iff (θ : ∀ s, Setoid (model.carrier s)) :
    vocabulary.Sound data.system θ ↔
      ¬ ((θ (some false)).r false true ∧ (θ (some true)).r false true) := by
  refine ⟨fun h => (descends_iff θ).mp (h.2.2 none equality rfl), fun h =>
    ⟨structural θ, fun _ _ hQ => False.elim hQ, ?_⟩⟩
  intro s c hc
  cases s with
  | some _ => exact False.elim hc
  | none =>
    obtain rfl : c = equality := hc
    exact (descends_iff θ).mpr h

/-- Keep equality on the input while varying the two output setoids independently. -/
def candidate (R T : Setoid Bool) : ∀ s, Setoid (model.carrier s)
  | none => ⊥
  | some false => R
  | some true => T

/-- Definition 17.4 on the same records and input quotient. Merging either pair
alone is sound. Merging both changes the truth of the conjunction. -/
theorem sound_pair :
    vocabulary.Sound data.system (candidate ⊤ ⊥) ∧
    vocabulary.Sound data.system (candidate ⊥ ⊤) ∧
    ¬ vocabulary.Sound data.system (candidate ⊤ ⊤) :=
  ⟨(sound_iff _).mpr fun h => Bool.false_ne_true h.2,
    (sound_iff _).mpr fun h => Bool.false_ne_true h.1,
    fun h => (sound_iff _).mp h ⟨trivial, trivial⟩⟩

end SHIGURE.Occurrence.OutputEquality
