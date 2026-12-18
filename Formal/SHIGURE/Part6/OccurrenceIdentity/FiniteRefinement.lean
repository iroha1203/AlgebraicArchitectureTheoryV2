import Formal.SHIGURE.Part6.OccurrenceIdentity.CompleteRecords
import Formal.SHIGURE.Part6.OccurrenceIdentity.RefinementBound

/-! # Iterative refinement with separating contexts (Proposition 17.8)

## Implementation notes

A probe stores the actual chain of operation substitutions. Its partial reading
gives the semantics in Setting 17.5. At a leaf we only compare values attained
by the reading. This permits the truth readings of Chapter 17, whose Lean
representation uses propositions, to be evaluated with their own truth tables.
Using equality on the entire type of propositions would require classical choice.

Each partition is represented by a finite list of tests. Refinement appends
their pullbacks along all one-coordinate sections. The old tests include
the domains, so the new tests compare output blocks only where defined.
Keeping the tests instead of numbering the blocks retains a witness at each split.
-/

namespace SHIGURE.Occurrence

universe u

variable {σ : Signature.{u}} {A : Structure σ}

/-- A separating context in Proposition 17.8 is a finite path ending at a
basic observation. Domain tests come from the input tables. -/
inductive Probe (D : Complete A) : σ.SortType → Type (u + 1)
  | leaf {s} {Z : Type u} (f : A.carrier s → Part Z) (hf : Generated D s Z f)
      (defined : ∀ x, Decidable (f x).Dom) (same : ∀ x y, Decidable (f x = f y)) : Probe D s
  | substOp {s} (e : Operation σ) (h : Hole A.carrier e.arity.inputs s)
      (defined : ∀ x, Decidable (A.applyOp e x).Dom)
      (c : Probe D e.arity.output) : Probe D s

variable {D : Complete A} {s : σ.SortType}

namespace Probe

/-- The heterogeneous observation of a path, with strict substitution. -/
def view : {t : σ.SortType} → Probe D t → Σ Z : Type u, A.carrier t → Part Z
  | _, .leaf f _ _ _ => ⟨_, f⟩
  | _, .substOp e h _ c => ⟨c.view.1, fun x => (A.applyOp e (h.fill x)).bind c.view.2⟩

/-- Every computed path denotes a generated context of Setting 17.5. -/
theorem generated (c : Probe D s) : Generated D s c.view.1 c.view.2 := by
  induction c with
  | leaf _ hf => exact hf
  | substOp e h _ _ ih => exact .substOp e h ih

/-- Domain evaluation for a composed partial reading propagates undefinedness. -/
def defined : {t : σ.SortType} → (c : Probe D t) → ∀ x, Decidable (c.view.2 x).Dom
  | _, .leaf _ _ d _, x => d x
  | _, .substOp e h d c, x => by
    let a := A.applyOp e (h.fill x)
    change Decidable (a.bind c.view.2).Dom
    letI : Decidable a.Dom := d _
    by_cases ha : a.Dom
    · rw [ha.bind]
      exact c.defined _
    · exact isFalse fun hb => ha hb.of_bind

/-- Compare both definedness and values using just tests available along the path. -/
def same : {t : σ.SortType} → (c : Probe D t) → ∀ x y, Decidable (c.view.2 x = c.view.2 y)
  | _, .leaf _ _ _ eq, x, y => eq x y
  | _, .substOp e h d c, x, y => by
    let a := A.applyOp e (h.fill x)
    let b := A.applyOp e (h.fill y)
    change Decidable (a.bind c.view.2 = b.bind c.view.2)
    letI : Decidable a.Dom := d _
    letI : Decidable b.Dom := d _
    by_cases ha : a.Dom
    · rw [ha.bind]
      by_cases hb : b.Dom
      · rw [hb.bind]
        exact c.same _ _
      · rw [Part.eq_none_iff'.mpr hb, Part.bind_none, Part.eq_none_iff']
        letI := c.defined (a.get ha)
        infer_instance
    · rw [Part.eq_none_iff'.mpr ha, Part.bind_none, eq_comm, Part.eq_none_iff']
      letI : Decidable (b.bind c.view.2).Dom := (Probe.substOp e h d c).defined y
      infer_instance

/-- Proposition 17.8 supplies evaluation and decidable equality of the
result type. These data suffice for a partial basic reading. -/
def ofPart {Z : Type u} (f : A.carrier s → Part Z) (hf : Generated D s Z f)
    [DecidableEq Z] [∀ x, Decidable (f x).Dom] : Probe D s :=
  .leaf f hf (fun _ => inferInstance) fun x y =>
    decidable_of_iff ((f x).toOption = (f y).toOption) (by
      constructor
      · intro h
        simpa only [Part.of_toOption] using congrArg Part.ofOption h
      · intro h
        exact Option.ext fun a => by rw [Part.toOption_eq_some_iff, Part.toOption_eq_some_iff, h])

/-- Total quantity, identity and other value readings need only value equality. -/
def ofTotal {Z : Type u} (f : A.carrier s → Z)
    (hf : Generated D s Z (fun x => Part.some (f x))) [DecidableEq Z] : Probe D s :=
  ofPart (fun x => Part.some (f x)) hf

/-- A truth table implements a basic domain or relation observation without
any equality test on arbitrary propositions. -/
def ofTruth (f : A.carrier s → Prop)
    (hf : Generated D s _ (fun x => truth.{u} (f x))) [DecidablePred f] : Probe D s :=
  .leaf _ hf (fun _ => isTrue trivial) fun x y =>
    decidable_of_iff (f x ↔ f y) (truth_eq_iff.{u} _ _).symm

end Probe

/-- Finite input tables of Setting 17.5. Coverage is required only at the
five kinds of leaves and for individual operation sections. No bound on
substitution depth and no list of composite readings is supplied. -/
structure FiniteReadings (D : Complete A) where
  /-- Basic readings per sort, as in Proposition 17.8. -/
  basic : ∀ s, List (Probe D s)
  /-- All ways of varying one argument of any operation. -/
  steps : ∀ s, List (Σ e : Operation σ, Hole A.carrier e.arity.inputs s)
  /-- The section enumeration is exhaustive. -/
  mem_steps : ∀ s e h, ⟨e, h⟩ ∈ steps s
  /-- Domain decisions from the complete tables. -/
  defined : ∀ e x, Decidable (A.applyOp e x).Dom
  /-- All domain readings occur in the initial list. -/
  domain : ∀ s p (h : Hole A.carrier (σ.partialArity p).inputs s),
    ∃ c ∈ basic s, c.view = ⟨_, fun x => truth.{u} (h.fill x ∈ A.partialDomain p)⟩
  /-- All relation readings occur in the initial list. -/
  relation : ∀ s r (h : Hole A.carrier (σ.relInputs r) s),
    ∃ c ∈ basic s, c.view = ⟨_, fun x => truth.{u} (h.fill x ∈ A.relation r)⟩
  /-- All quantity readings occur in the initial list. -/
  quantity : ∀ s q (h : Hole A.carrier (σ.quantityArity q).inputs s),
    ∃ c ∈ basic s, c.view = ⟨_, fun x => Part.some (A.quantity q (h.fill x))⟩
  /-- Identity readings occur for every fixed sort. -/
  fixed : ∀ s, s ∈ D.fixed → ∃ c ∈ basic s, c.view = ⟨_, Part.some⟩
  /-- All remaining specified evaluations occur in the initial list. -/
  extra : ∀ s Z f, D.extra s Z f → ∃ c ∈ basic s, c.view = ⟨Z, f⟩

namespace FiniteReadings

variable (R : FiniteReadings D)

/-- Round zero uses the basic readings. Each later round keeps every test
and pulls back all tests of the previous output partitions. -/
def round : ℕ → ∀ t, List (Probe D t)
  | 0, t => R.basic t
  | n + 1, t => round n t ++ (R.steps t).flatMap fun a =>
    (round n a.1.arity.output).map (Probe.substOp a.1 a.2 (R.defined a.1))

/-- The partition represented by the finite test list at a specified depth. -/
def partition (n : ℕ) (t) : Setoid (A.carrier t) where
  r x y := ∀ c ∈ R.round n t, c.view.2 x = c.view.2 y
  iseqv := ⟨fun _ _ _ => rfl, fun h c hc => (h c hc).symm,
    fun h k c hc => (h c hc).trans (k c hc)⟩

/-- The initial partition compares all basic readings, including undefinedness. -/
theorem partition_zero_iff (x y : A.carrier s) :
    (R.partition 0 s).r x y ↔ ∀ c ∈ R.basic s, c.view.2 x = c.view.2 y := Iff.rfl

/-- Every refinement preserves distinctions made earlier. -/
theorem partition_mono (n : ℕ) (t) (x y : A.carrier t)
    (h : (R.partition (n + 1) t).r x y) : (R.partition n t).r x y := by
  intro c hc
  apply h
  rw [round]
  exact List.mem_append_left _ hc

/-- Each split has a computable witness. The search order prioritizes
separators already found at shorter depths. -/
def separate? (n : ℕ) (t) (x y : A.carrier t) : Option (Probe D t) :=
  (R.round n t).find? fun c => !@decide _ (c.same x y)

/-- No separation at a specified depth is the executable block test. -/
theorem separate?_eq_none_iff (n : ℕ) (x y : A.carrier s) :
    R.separate? n s x y = none ↔ (R.partition n s).r x y := by
  simp only [separate?, List.find?_eq_none, Bool.not_eq_true', decide_eq_false_iff_not,
    not_not, partition]

/-- A returned witness is a generated separating context, at any depth. -/
theorem separate?_sound {n : ℕ} {x y : A.carrier s} {c : Probe D s}
    (h : R.separate? n s x y = some c) :
    Generated D s c.view.1 c.view.2 ∧ c.view.2 x ≠ c.view.2 y := by
  refine ⟨c.generated, ?_⟩
  have ht := List.find?_some h
  simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using ht

/-- A deeper partition refines every earlier one, by iteration of the step. -/
theorem partition_le {m n : ℕ} (hmn : m ≤ n) {x y : A.carrier s}
    (h : (R.partition n s).r x y) : (R.partition m s).r x y := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (R.partition_mono _ _ _ _ h)

/-- Every block at every round preserves each initial reading. -/
theorem basic_eq {n : ℕ} {x y : A.carrier s} (h : (R.partition n s).r x y)
    {Z : Type u} {f : A.carrier s → Part Z}
    (hf : ∃ c ∈ R.basic s, c.view = ⟨Z, f⟩) : f x = f y := by
  obtain ⟨c, hc, he⟩ := hf
  have h0 := (R.partition_zero_iff x y).mp (R.partition_le (Nat.zero_le n) h) c hc
  rw [he] at h0
  exact h0

/-- The current input block already fixes definedness of every section.
For a partial operation this uses its domain truth reading from Setting 17.5. -/
theorem domain_iff {n : ℕ} {x y : A.carrier s} (h : (R.partition n s).r x y)
    (e : Operation σ) (k : Hole A.carrier e.arity.inputs s) :
    (A.applyOp e (k.fill x)).Dom ↔ (A.applyOp e (k.fill y)).Dom := by
  cases e with
  | total _ | quantity _ => exact Iff.rfl
  | partialOp p => exact (truth_eq_iff.{u} _ _).mp (R.basic_eq h (R.domain s p k))

/-- A pair that survives a round maps into one old output block wherever
the section is defined. This is the pullback part of Proposition 17.8. -/
theorem partition_output {n : ℕ} {x y : A.carrier s}
    (h : (R.partition (n + 1) s).r x y)
    (e : Operation σ) (k : Hole A.carrier e.arity.inputs s)
    (hx : (A.applyOp e (k.fill x)).Dom) (hy : (A.applyOp e (k.fill y)).Dom) :
    (R.partition n e.arity.output).r
      ((A.applyOp e (k.fill x)).get hx) ((A.applyOp e (k.fill y)).get hy) := by
  intro c hc
  rw [← hx.bind c.view.2, ← hy.bind c.view.2]
  apply h (.substOp e k (R.defined e) c)
  rw [round]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨⟨e, k⟩, R.mem_steps s e k, List.mem_map_of_mem hc⟩

/-- Strict substitution preserves equality when definedness agrees and
both defined outputs agree under the continuation. -/
private theorem bind_eq {X Z : Type u} {a b : Part X} (f : X → Part Z)
    (hd : a.Dom ↔ b.Dom) (hv : ∀ ha hb, f (a.get ha) = f (b.get hb)) :
    a.bind f = b.bind f := by
  by_cases ha : a.Dom
  · rw [ha.bind, (hd.mp ha).bind]
    exact hv _ _
  · rw [Part.eq_none_iff'.mpr ha, Part.eq_none_iff'.mpr (mt hd.mpr ha)]

/-- The step is exactly intersection with inverse images of current output
partitions, putting undefined results in a separate block. -/
theorem partition_succ_iff (n : ℕ) (x y : A.carrier s) :
    (R.partition (n + 1) s).r x y ↔ (R.partition n s).r x y ∧
      ∀ e (k : Hole A.carrier (Operation.arity e).inputs s),
        ((A.applyOp e (k.fill x)).Dom ↔ (A.applyOp e (k.fill y)).Dom) ∧
        ∀ hx hy, (R.partition n e.arity.output).r
          ((A.applyOp e (k.fill x)).get hx) ((A.applyOp e (k.fill y)).get hy) := by
  constructor
  · intro h
    exact ⟨R.partition_mono _ _ _ _ h, fun e k =>
      ⟨R.domain_iff h e k, R.partition_output h e k⟩⟩
  · rintro ⟨h, he⟩ c hc
    rw [round] at hc
    rcases List.mem_append.mp hc with hold | hnew
    · exact h c hold
    obtain ⟨⟨e, k⟩, _, hm⟩ := List.mem_flatMap.mp hnew
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    exact bind_eq b.view.2 (he e k).1 fun hx hy => (he e k).2 hx hy b hb

/-- At stationarity, induction on the full grammar proves completeness
without putting a depth assumption on a generated context. -/
theorem agreement_of_stable {n : ℕ}
    (stable : ∀ t a b, (R.partition n t).r a b → (R.partition (n + 1) t).r a b)
    {x y : A.carrier s} (h : (R.partition n s).r x y) :
    (D.vocabulary.agreement s).r x y := by
  apply (D.agreement_iff s x y).mpr
  intro Z f hf
  induction hf with
  | domain p k => exact R.basic_eq h (R.domain _ p k)
  | relation r k => exact R.basic_eq h (R.relation _ r k)
  | quantity q k => exact R.basic_eq h (R.quantity _ q k)
  | fixed hs => exact R.basic_eq h (R.fixed _ hs)
  | extra hf => exact R.basic_eq h (R.extra _ _ _ hf)
  | substOp e k _ ih =>
    exact bind_eq _ (R.domain_iff h e k) fun hx hy =>
      ih (R.partition_output (stable _ _ _ h) e k hx hy)

/-- Context-equivalent occurrences are never separated at any depth. -/
theorem partition_of_agreement (n : ℕ) {x y : A.carrier s}
    (h : (D.vocabulary.agreement s).r x y) : (R.partition n s).r x y :=
  fun c _ => (D.agreement_iff s x y).mp h _ _ c.generated

variable [Fintype σ.SortType] [∀ t, Fintype (A.carrier t)]

/-- Proposition 17.8. At most one strict refinement per occurrence suffices.
The bound also covers an empty sort family or empty carriers. -/
theorem partition_card_iff (x y : A.carrier s) :
    (R.partition (Fintype.card (Σ t, A.carrier t)) s).r x y ↔
      (D.vocabulary.agreement s).r x y := by
  obtain ⟨n, hn, hs⟩ := exists_stable_refinement R.partition R.partition_mono
  exact ⟨fun h => R.agreement_of_stable hs (R.partition_le hn h), R.partition_of_agreement _⟩

/-- The explicitly bounded search for a separating context of Proposition 17.8. -/
def separator? (t) (x y : A.carrier t) : Option (Probe D t) :=
  R.separate? (Fintype.card (Σ i, A.carrier i)) t x y

/-- Proposition 17.8, the negative result of the search decides (17.2). -/
theorem separator?_eq_none_iff (x y : A.carrier s) :
    R.separator? s x y = none ↔ (D.vocabulary.agreement s).r x y :=
  (R.separate?_eq_none_iff _ x y).trans (R.partition_card_iff x y)

/-- Proposition 17.8, a pair outside (17.2) receives an actual generated
context whose partial values differ, including differences of definedness. -/
theorem separator?_complete {x y : A.carrier s}
    (h : ¬ (D.vocabulary.agreement s).r x y) :
    ∃ c, R.separator? s x y = some c ∧
      Generated D s c.view.1 c.view.2 ∧ c.view.2 x ≠ c.view.2 y := by
  cases he : R.separator? s x y with
  | none => exact False.elim (h ((R.separator?_eq_none_iff x y).mp he))
  | some c => exact ⟨c, rfl, R.separate?_sound he⟩

end FiniteReadings

end SHIGURE.Occurrence
