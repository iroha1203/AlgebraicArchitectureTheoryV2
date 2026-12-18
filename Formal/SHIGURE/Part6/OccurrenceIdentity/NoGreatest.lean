import Formal.SHIGURE.Part6.OccurrenceIdentity.ContextEquivalence
import Mathlib.Data.Setoid.Basic

/-! # Sound identifications without a greatest element (Example 17.7)

## Implementation notes

The two signatures distinguish a partially recorded domain from a total identity
with one explicitly absent graph entry. We keep the signed rows of Definition 17.1
directly, since completing the domain at `c` or recording the full complement of the
identity graph would change the available quotients. Both examples use the same
constant evaluator on every quotient. The order on families of setoids is inclusion
at each sort, so a coarsest sound identification is an `IsGreatest` element.
-/

namespace SHIGURE.Occurrence.NoGreatest

/-- The three occurrences of Example 17.7, named as in the two partitions. -/
inductive Point where
  | a | b | c
  deriving DecidableEq

open Point

/-- The partition `{a,c} | {b}` in Example 17.7. -/
def mergeAC (_ : Unit) : Setoid Point := Setoid.ker fun x => decide (x = b)

/-- The partition `{a} | {b,c}` in Example 17.7. -/
def mergeBC (_ : Unit) : Setoid Point := Setoid.ker fun x => decide (x = a)

/-- Example 17.7. Any upper bound identifies all three occurrences via `c`. -/
theorem eq_top_of_merges {θ : Unit → Setoid Point} (ha : mergeAC ≤ θ) (hb : mergeBC ≤ θ) :
    θ = ⊤ := by
  have hc : ∀ x, (θ ()).r x c := by
    intro x
    cases x with
    | a => exact ha () (show (mergeAC ()).r a c from rfl)
    | b => exact hb () (show (mergeBC ()).r b c from rfl)
    | c => exact (θ ()).refl c
  funext s
  exact Setoid.eq_top_iff.mpr fun x y => (θ ()).trans (hc x) ((θ ()).symm (hc y))

/-- The total constant reading of Example 17.7 and its prescribed quotient evaluation. -/
def constant {S : Type} (s : S) : Reading (fun _ => Point) s where
  Result := Unit
  read := fun _ => Part.some ()
  prescribed := fun _ => some fun _ => Part.some ()

/-- Example 17.7 has only the constant reading and no designated full subsets. -/
def vocabulary (σ : Signature.{0}) : Vocabulary (σ := σ) (fun _ => Point) where
  subsets := fun _ => ∅
  uses := fun s => {constant s}

/-- For the constant vocabulary of Example 17.7, conditions 2 and 3 of
Definition 17.4 hold for every partition. -/
private theorem sound_iff {σ : Signature.{0}} (P : System (σ := σ) (fun _ => Point))
    (θ : σ.SortType → Setoid Point) :
    (vocabulary σ).Sound P θ ↔ P.Extends θ ∧ P.Functional θ ∧ P.Compatible θ := by
  rw [← P.separated_iff_compatible]
  refine ⟨And.left, fun h => ⟨h, fun _ _ hQ => False.elim hQ, ?_⟩⟩
  intro s f hf
  obtain rfl : f = constant s := hf
  exact ⟨fun _ => Part.some (), fun _ hg => (Option.some.inj hg).symm, fun _ => rfl⟩

/-- One unary partial symbol `p` in the first system of Example 17.7. -/
abbrev partialSig : Signature where
  SortType := Unit
  Total := Empty
  Partial := Unit
  Rel := Empty
  Quantity := Empty
  totalArity := Empty.elim
  partialArity := fun _ => ⟨[()], ()⟩
  relInputs := Empty.elim
  quantityArity := Empty.elim

/-- Example 17.7 records `p(a) = a` and undefinedness at `b`, leaving `c` unrecorded. -/
def partialRecords : System (σ := partialSig) (fun _ => Point) where
  fixed := ∅
  request := fun _ _ _ => False
  rows sign
    | .domain _ => fun x => x.head = if sign then a else b
    | .graph (.partialOp _) => fun x => sign = true ∧ x.head = a ∧ x.tail.head = a
    | .graph (.total t) => nomatch t
    | .graph (.quantity q) => nomatch q
    | .relation r => nomatch r
  output_domain := fun _ _ hx => hx.2.2

/-- Example 17.7. The two opposite domain records give the only obstruction
to soundness for the partially recorded operation. -/
theorem partial_sound_iff (θ : Unit → Setoid Point) :
    (vocabulary partialSig).Sound partialRecords θ ↔ ¬ (θ ()).r a b := by
  rw [sound_iff]
  constructor
  · intro h hab
    apply h.2.2.2 (.domain ()) (.cons a .empty) (.cons b .empty) rfl rfl
    intro s i
    cases i with
    | here => exact hab
    | there j => nomatch j
  · intro hab
    refine ⟨fun _ _ _ h => False.elim h, ?_, fun _ h => False.elim h, ?_⟩
    · intro e x y hx hy _
      cases e with
      | total t => nomatch t
      | quantity q => nomatch q
      | partialOp p =>
        rw [hx.2.1, hy.2.1]
    · intro t x y hx hy h
      cases t with
      | relation r => nomatch r
      | domain p =>
        have hxy : (θ ()).r x.head y.head := h .here
        rw [show x.head = a from hx, show y.head = b from hy] at hxy
        exact hab hxy
      | graph e =>
        cases e with
        | total g => nomatch g
        | quantity q => nomatch q
        | partialOp p => exact Bool.false_ne_true hy.1

/-- One unary total symbol `T` in the second system of Example 17.7. -/
abbrev totalSig : Signature where
  SortType := Unit
  Total := Unit
  Partial := Empty
  Rel := Empty
  Quantity := Empty
  totalArity := fun _ => ⟨[()], ()⟩
  partialArity := Empty.elim
  relInputs := Empty.elim
  quantityArity := Empty.elim

/-- The full identity graph and the single negative entry `T(a) ≠ b` of Example 17.7.
Graph rows store the output before the input. -/
def identityRecords : System (σ := totalSig) (fun _ => Point) where
  fixed := ∅
  request := fun _ _ _ => False
  rows sign
    | .graph (.total _) => fun x =>
      if sign then x.head = x.tail.head else x.tail.head = a ∧ x.head = b
    | .graph (.partialOp p) | .domain p => nomatch p
    | .graph (.quantity q) => nomatch q
    | .relation r => nomatch r
  output_domain := fun p => nomatch p

/-- Example 17.7. The identity respects every partition, but merging `a` and
`b` makes the recorded output at `a` coincide with the explicitly absent one. -/
theorem identity_sound_iff (θ : Unit → Setoid Point) :
    (vocabulary totalSig).Sound identityRecords θ ↔ ¬ (θ ()).r a b := by
  rw [sound_iff]
  constructor
  · intro h hab
    apply h.2.2.2 (.graph (.total ())) (.cons a (.cons a .empty)) (.cons b (.cons a .empty))
      rfl ⟨rfl, rfl⟩
    intro s i
    cases i with
    | here => exact hab
    | there j =>
      cases j with
      | here => exact (θ ()).refl a
      | there k => nomatch k
  · intro hab
    refine ⟨fun _ _ _ h => False.elim h, ?_, fun _ h => False.elim h, ?_⟩
    · intro e x y hx hy h
      cases e with
      | partialOp p => nomatch p
      | quantity q => nomatch q
      | total g =>
        rw [show x.head = x.tail.head from hx, show y.head = y.tail.head from hy]
        exact h .here
    · intro t x y hx hy h
      cases t with
      | relation r => nomatch r
      | domain p => nomatch p
      | graph e =>
        cases e with
        | partialOp p => nomatch p
        | quantity q => nomatch q
        | total g =>
          have hi : (θ ()).r x.tail.head y.tail.head := h (.there .here)
          have ho : (θ ()).r x.head y.head := h .here
          change y.tail.head = a ∧ y.head = b at hy
          rw [hy.1] at hi
          rw [show x.head = x.tail.head from hx, hy.2] at ho
          exact hab ((θ ()).trans ((θ ()).symm hi) ho)

/-- The common order argument of Example 17.7, applied after checking the signed rows. -/
private theorem partitions (S : Set (Unit → Setoid Point))
    (h : ∀ θ, θ ∈ S ↔ ¬ (θ ()).r a b) :
    mergeAC ∈ S ∧ mergeBC ∈ S ∧ ⊤ ∉ S ∧ ¬ ∃ θ, IsGreatest S θ := by
  have ha := (h mergeAC).mpr Bool.false_ne_true
  have hb := (h mergeBC).mpr (Ne.symm Bool.false_ne_true)
  have ht : ⊤ ∉ S := fun htop => (h ⊤).mp htop trivial
  refine ⟨ha, hb, ht, ?_⟩
  rintro ⟨θ, hθ, hle⟩
  exact ht (eq_top_of_merges (hle ha) (hle hb) ▸ hθ)

/-- Example 17.7, first case. Both partitions preserve the partial records,
and there is no coarsest sound identification. -/
theorem partial_no_greatest :
    (vocabulary partialSig).Sound partialRecords mergeAC ∧
    (vocabulary partialSig).Sound partialRecords mergeBC ∧
    ¬ (vocabulary partialSig).Sound partialRecords ⊤ ∧
    ¬ ∃ θ, IsGreatest {φ | (vocabulary partialSig).Sound partialRecords φ} θ :=
  partitions {φ | (vocabulary partialSig).Sound partialRecords φ} partial_sound_iff

/-- Example 17.7, second case. Both partitions preserve the identity graph and
the specified absence, and there is no coarsest sound identification. -/
theorem identity_no_greatest :
    (vocabulary totalSig).Sound identityRecords mergeAC ∧
    (vocabulary totalSig).Sound identityRecords mergeBC ∧
    ¬ (vocabulary totalSig).Sound identityRecords ⊤ ∧
    ¬ ∃ θ, IsGreatest {φ | (vocabulary totalSig).Sound identityRecords φ} θ :=
  partitions {φ | (vocabulary totalSig).Sound identityRecords φ} identity_sound_iff

end SHIGURE.Occurrence.NoGreatest
