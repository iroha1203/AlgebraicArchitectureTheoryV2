import Mathlib.Data.Set.Image
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic

/-! # Outputs from observations on the actual image

Theorem 20.4 and §20.3. The type of inputs may already be a fiber of the
known information. No choice of an output on an impossible observation
is required, even when the output type is empty.

## Implementation notes

An output function and a relation of valid outputs have distinct interfaces.
Only the former descends uniquely. Indexing common candidates by a reading
also lets the parameter type change with that reading, as in (20.3).
The notation for sufficiency puts the observation first, as in selection,
and uses mathlib's factors-through predicate.
-/

namespace SHIGURE.Query

universe u v w z
variable {U : Type u} {B : Type v} {Z : Type w}

/-- Theorem 20.4(2). The output agrees on every observation fiber. -/
abbrev Sufficient (q : U → B) (f : U → Z) : Prop :=
  Function.FactorsThrough f q

/-- Theorem 20.4. Existence and uniqueness on the image are equivalent
to fiberwise constancy, including the empty image. -/
theorem factor_iff (q : U → B) (f : U → Z) :
    (∃! g : Set.range q → Z, f = g ∘ Set.rangeFactorization q) ↔ Sufficient q f := by
  constructor
  · rintro ⟨g, rfl, -⟩ x y h
    exact congrArg g (Subtype.ext h)
  · intro h
    let g : Set.range q → Z := fun b => f b.property.choose
    have hg (x : U) : f x = g (Set.rangeFactorization q x) :=
      h (Set.rangeFactorization q x).property.choose_spec.symm
    refine ⟨g, funext hg, ?_⟩
    intro g' h'
    funext b
    obtain ⟨b, x, rfl⟩ := b
    exact (congrFun h' x).symm.trans (hg x)

/-- An output recovered on the actual image gives the same value on
inputs that agree on a finer observation. -/
theorem Sufficient.refine {q : U → B} {f : U → Z} (h : Sufficient q f)
    {B' : Type z} {q' : U → B'} (e : ∀ ⦃x y⦄, q' x = q' y → q x = q y) :
    Sufficient q' f := fun _ _ h' => h (e h')

/-- The Boolean test in §20.2 uses the two truth values as its codomain. -/
theorem test_iff (q : U → B) (p : U → Prop) [DecidablePred p] :
    (∃! g : Set.range q → Bool, (fun x => decide (p x)) = g ∘ Set.rangeFactorization q) ↔
      ∀ x y, q x = q y → (p x ↔ p y) := by
  rw [factor_iff]
  constructor
  · intro h x y e
    have d : decide (p x) = decide (p y) := h e
    exact ⟨fun hx => of_decide_eq_true (d.symm.trans (decide_eq_true hx)),
      fun hy => of_decide_eq_true (d.trans (decide_eq_true hy))⟩
  · intro h x y e
    by_cases hx : p x
    · exact (decide_eq_true hx).trans (decide_eq_true ((h x y e).mp hx)).symm
    · exact (decide_eq_false hx).trans (decide_eq_false (mt (h x y e).mpr hx)).symm

/-- §20.3. Candidates valid at every input giving the specified reading.
Membership is the first quantifier order in (20.3). -/
def common (q : U → B) {C : B → Type w} (valid : ∀ b, U → C b → Prop) (b : B) : Set (C b) :=
  {c | ∀ x, q x = b → valid b x c}

/-- The fixed candidate is tested at all inputs in the fiber. -/
theorem mem_common {q : U → B} {C : B → Type w} {valid : ∀ b, U → C b → Prop}
    {b : B} {c : C b} : c ∈ common q valid b ↔ ∀ x, q x = b → valid b x c := Iff.rfl

/-- The last quantifier order of (20.3) implies the middle one. -/
theorem pointwise_of_common {q : U → B} {C : B → Type w}
    {valid : ∀ b, U → C b → Prop} {b : B} (h : (common q valid b).Nonempty) :
    ∀ x, q x = b → ∃ c, valid b x c := by
  obtain ⟨c, hc⟩ := h
  exact fun x hx => ⟨c, hc x hx⟩

/-- §20.3. A single answer at each realizable reading exists precisely
when each intersection of valid sets is inhabited. -/
theorem choose_common_iff (q : U → B) {C : B → Type w} (valid : ∀ b, U → C b → Prop) :
    (∃ g : (b : Set.range q) → C b.val, ∀ b, ∀ x, q x = b.val → valid b.val x (g b)) ↔
      ∀ b : Set.range q, (common q valid b.val).Nonempty := by
  constructor
  · rintro ⟨g, hg⟩ b
    exact ⟨g b, hg b⟩
  · intro h
    exact ⟨fun b => (h b).choose, fun b => (h b).choose_spec⟩

/-- A concrete output procedure for a fixed candidate type as in §20.3.
It must select its answer using only the observed value. -/
def Selects (q : U → B) (valid : U → Z → Prop) : Prop :=
  ∃ g : Set.range q → Z, ∀ x, valid x (g (Set.rangeFactorization q x))

/-- Criterion for a common concrete output, in the form used by §21.3. -/
theorem selects_iff (q : U → B) (valid : U → Z → Prop) :
    Selects q valid ↔ ∀ b : Set.range q, ∃ c, ∀ x, q x = b.val → valid x c := by
  rw [← show (∃ g : Set.range q → Z, ∀ b, ∀ x, q x = b.val → valid x (g b)) ↔
      ∀ b : Set.range q, ∃ c, ∀ x, q x = b.val → valid x c from
    choose_common_iff q (C := fun _ => Z) (fun _ => valid)]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, fun b x h => ?_⟩
    rw [← show Set.rangeFactorization q x = b from Subtype.ext h]
    exact hg x
  · rintro ⟨g, hg⟩
    exact ⟨g, fun x => hg _ x rfl⟩

/-- The fixed-function case of selection recovers Theorem 20.4. -/
theorem selects_eq_iff (q : U → B) (f : U → Z) :
    Selects q (fun x z => f x = z) ↔ Sufficient q f := by
  constructor
  · rintro ⟨g, hg⟩ x y e
    exact (hg x).trans ((congrArg g (Subtype.ext e)).trans (hg y).symm)
  · intro h
    obtain ⟨g, hg, -⟩ := (factor_iff q f).mpr h
    exact ⟨g, fun x => congrFun hg x⟩

end SHIGURE.Query
