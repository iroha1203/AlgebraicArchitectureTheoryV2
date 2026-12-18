import Formal.SHIGURE.Part6.PartialPresentations.Connectives
import Formal.SHIGURE.Part6.PartialPresentations.PresentationCompletion
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Lattice

/-! # Read-once completeness over independent slots (Theorem 18.8)

## Implementation notes

The atoms are parameters so that the classical and three-valued readings
can be supplied at a fixed input. The list of leaf occurrences is finite.
Each leaf can use an arbitrary
set of slots, for example when an unknown input selects a table entry.
Pairwise disjointness is imposed across leaf occurrences. The proof
works even if a leaf internally repeats a slot, provided its own reading
is exact. A corollary handles finite lists without repeated slots.

Independence concerns the product of the realizable assignments of whole
atoms. Individual slots of one atom may be correlated. Using a total
assignment for this product is harmless on a nonempty fiber, since any
completion supplies the unused coordinates. Only the slots in the formula
are compared. The proof first combines assignments, then uses locality to
combine classical truth values.
-/

namespace SHIGURE.Observation

universe u v
variable {α : Type v} {β : Type u} {σ : Signature.{u}} {F : Frame σ}

/-- The quantifier-free syntax of Theorem 18.8, with one leaf per atomic occurrence. -/
inductive QF (α : Type v)
  | atom (a : α)
  | neg (p : QF α)
  | conj (p q : QF α)
  | disj (p q : QF α)

namespace QF

/-- Atomic occurrences in reading order, for hypotheses local to the formula. -/
def atoms : QF α → List α
  | .atom a => [a]
  | .neg p => p.atoms
  | .conj p q | .disj p q => p.atoms ++ q.atoms

/-- All slots used by some leaf, including arbitrary infinite supports. -/
def slots (φ : QF α) (use : α → Set β) : Set β :=
  match φ with
  | .atom a => use a
  | .neg p => p.slots use
  | .conj p q | .disj p q => p.slots use ∪ q.slots use

/-- Every slot belongs to the support of a specific occurrence. -/
theorem mem_slots (φ : QF α) (use : α → Set β) (i : β) :
    i ∈ φ.slots use ↔ ∃ a ∈ φ.atoms, i ∈ use a := by
  induction φ <;> simp [atoms, slots, *, or_and_right, exists_or]

/-- Disjoint supports across the two lists imply disjoint unions of supports. -/
theorem disjoint_slots {p q : QF α} {use : α → Set β}
    (h : ∀ a ∈ p.atoms, ∀ b ∈ q.atoms, Disjoint (use a) (use b)) :
    Disjoint (p.slots use) (q.slots use) := by
  apply Set.disjoint_left.mpr
  intro i hi hj
  obtain ⟨a, ha, hia⟩ := (p.mem_slots use i).mp hi
  obtain ⟨b, hb, hib⟩ := (q.mem_slots use i).mp hj
  exact Set.disjoint_left.mp (h a ha b hb) hia hib

/-- Classical semantics at a completion, for comparison with (18.2). -/
def Holds (φ : QF α) (sat : α → World F → Prop) (w : World F) : Prop :=
  match φ with
  | .atom a => sat a w
  | .neg p => ¬ p.Holds sat w
  | .conj p q => p.Holds sat w ∧ q.Holds sat w
  | .disj p q => p.Holds sat w ∨ q.Holds sat w

/-- Construction 18.5 on the quantifier-free fragment, given the atomic readings. -/
def eval (φ : QF α) (test : α → Truth) : Truth :=
  match φ with
  | .atom a => test a
  | .neg p => (p.eval test).neg
  | .conj p q => (p.eval test).conj (q.eval test)
  | .disj p q => (p.eval test).disj (q.eval test)

/-- Extension of the product of atomic projections in Theorem 18.8. -/
def Independent (φ : QF α) (P : Presentation F) (use : α → Set F.Slot) : Prop :=
  ∀ x : (i : F.Slot) → F.Value i,
    (∀ a ∈ φ.atoms, ∃ w ∈ P.Comp, ∀ i ∈ use a, w.slot i = x i) →
      ∃ w ∈ P.Comp, ∀ i ∈ φ.slots use, w.slot i = x i

variable {P : Presentation F} {use : α → Set F.Slot} {sat : α → World F → Prop}

/-- Locality of atomic truth in Theorem 18.8 propagates through all connectives. -/
theorem holds_congr (φ : QF α) {w z : World F}
    (hl : ∀ a ∈ φ.atoms, (∀ i ∈ use a, w.slot i = z.slot i) → (sat a w ↔ sat a z))
    (he : ∀ i ∈ φ.slots use, w.slot i = z.slot i) :
    φ.Holds sat w ↔ φ.Holds sat z := by
  induction φ with
  | atom a => exact hl a List.mem_cons_self he
  | neg p ih => exact not_congr (ih hl he)
  | conj p q ihp ihq | disj p q ihp ihq =>
    simp only [atoms, slots, Set.mem_union, List.mem_append, or_imp, forall_and] at hl he
    first
    | exact and_congr (ihp hl.1 he.1) (ihq hl.2 he.2)
    | exact or_congr (ihp hl.1 he.1) (ihq hl.2 he.2)

/-- The read-once hypothesis separates the two factors. A pair of assignments
realizable atom by atom thus has a single simultaneous extension. -/
theorem Independent.extend_pair {p q : QF α}
    (he : (p.conj q).Independent P use)
    (hd : Disjoint (p.slots use) (q.slots use))
    (x y : (i : F.Slot) → F.Value i)
    (hx : ∀ a ∈ p.atoms, ∃ w ∈ P.Comp, ∀ i ∈ use a, w.slot i = x i)
    (hy : ∀ a ∈ q.atoms, ∃ w ∈ P.Comp, ∀ i ∈ use a, w.slot i = y i) :
    ∃ w ∈ P.Comp, (∀ i ∈ p.slots use, w.slot i = x i) ∧
      ∀ i ∈ q.slots use, w.slot i = y i := by
  classical
  let f (i : F.Slot) := if i ∈ p.slots use then x i else y i
  have left (i) (hi : i ∈ p.slots use) : f i = x i := if_pos hi
  have right (i) (hi : i ∈ q.slots use) : f i = y i := if_neg (fun h => Set.disjoint_left.mp hd h hi)
  have mem {r : QF α} {a i} (ha : a ∈ r.atoms) (hi : i ∈ use a) : i ∈ r.slots use := by
    exact (r.mem_slots use i).mpr ⟨a, ha, hi⟩
  have hf : ∀ a ∈ (p.conj q).atoms, ∃ w ∈ P.Comp, ∀ i ∈ use a, w.slot i = f i := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨w, hw, hwi⟩ := hx a h
      exact ⟨w, hw, fun i hi => (hwi i hi).trans (left i (mem h hi)).symm⟩
    · obtain ⟨w, hw, hwi⟩ := hy a h
      exact ⟨w, hw, fun i hi => (hwi i hi).trans (right i (mem h hi)).symm⟩
  obtain ⟨w, hw, hwi⟩ := he f hf
  exact ⟨w, hw, fun i hi => (hwi i (Or.inl hi)).trans (left i hi),
    fun i hi => (hwi i (Or.inr hi)).trans (right i hi)⟩

/-- On a nonempty fiber, each factor inherits the extension property of Theorem 18.8. -/
theorem Independent.factors {p q : QF α} (he : (p.conj q).Independent P use)
    (hd : Disjoint (p.slots use) (q.slots use)) (hne : P.Comp.Nonempty) :
    p.Independent P use ∧ q.Independent P use := by
  obtain ⟨w, hw⟩ := hne
  constructor
  · intro x hx
    obtain ⟨z, hz, h, _⟩ := he.extend_pair hd x w.slot hx (fun _ _ => ⟨w, hw, fun _ _ => rfl⟩)
    exact ⟨z, hz, h⟩
  · intro y hy
    obtain ⟨z, hz, _, h⟩ := he.extend_pair hd w.slot y (fun _ _ => ⟨w, hw, fun _ _ => rfl⟩) hy
    exact ⟨z, hz, h⟩

/-- The product step in Theorem 18.8. Any two realizable classical outcomes
of the subformulas are realized together in a completion. -/
theorem Independent.combine {p q : QF α} (he : (p.conj q).Independent P use)
    (hd : Disjoint (p.slots use) (q.slots use))
    (hl : ∀ a ∈ p.atoms ++ q.atoms, ∀ w ∈ P.Comp, ∀ z ∈ P.Comp,
      (∀ i ∈ use a, w.slot i = z.slot i) → (sat a w ↔ sat a z))
    (w) (hw : w ∈ P.Comp) (z) (hz : z ∈ P.Comp) :
    ∃ v ∈ P.Comp, (p.Holds sat v ↔ p.Holds sat w) ∧ (q.Holds sat v ↔ q.Holds sat z) := by
  obtain ⟨v, hv, h, k⟩ := he.extend_pair hd w.slot z.slot
    (fun _ _ => ⟨w, hw, fun _ _ => rfl⟩) (fun _ _ => ⟨z, hz, fun _ _ => rfl⟩)
  exact ⟨v, hv, p.holds_congr (fun a ha => hl a (List.mem_append_left _ ha) v hv w hw) h,
    q.holds_congr (fun a ha => hl a (List.mem_append_right _ ha) v hv z hz) k⟩

section Values
variable {S : Set β} {p q : β → Prop} {a b : Truth}

/-- API for (18.2). On a nonempty family the two conclusive tests determine all three cases. -/
theorem value_of_tests (hne : S.Nonempty) (hy : a = .yes ↔ ∀ w ∈ S, p w)
    (hn : a = .no ↔ ∀ w ∈ S, ¬ p w) : value S p = some a := by
  cases a with
  | yes => exact (value_yes hne _).mpr (hy.mp rfl)
  | no => exact (value_no hne _).mpr (hn.mp rfl)
  | unknown =>
    apply (value_unknown hne _).mpr
    have h₁ : ¬ ∀ w ∈ S, p w := fun h => Truth.noConfusion (hy.mpr h)
    have h₂ : ¬ ∀ w ∈ S, ¬ p w := fun h => Truth.noConfusion (hn.mpr h)
    simp only [not_forall, not_not, exists_prop] at h₁ h₂
    exact ⟨h₂, h₁⟩

/-- Negation exchanges the two conclusive tests of Theorem 18.8. -/
theorem value_neg (hne : S.Nonempty) (hp : value S p = some a) :
    value S (fun w => ¬ p w) = some a.neg := by
  apply value_of_tests hne
  · rw [← value_no hne, hp]
    cases a <;> decide
  · simp only [not_not]
    rw [← value_yes hne, hp]
    cases a <;> decide

/-- The conjunction step of Theorem 18.8, using the product of possible outcomes. -/
theorem value_conj (hne : S.Nonempty) (hp : value S p = some a) (hq : value S q = some b)
    (mix : ∀ w ∈ S, ∀ z ∈ S, ∃ v ∈ S, (p v ↔ p w) ∧ (q v ↔ q z)) :
    value S (fun w => p w ∧ q w) = some (a.conj b) := by
  apply value_of_tests hne
  · simp only [forall_and]
    rw [← value_yes hne, ← value_yes hne, hp, hq]
    cases a <;> cases b <;> decide
  · have hf : (∀ w ∈ S, ¬ (p w ∧ q w)) ↔ (∀ w ∈ S, ¬ p w) ∨ (∀ w ∈ S, ¬ q w) := by
      constructor
      · intro h
        by_cases hl : ∀ w ∈ S, ¬ p w
        · exact Or.inl hl
        simp only [not_forall, not_not, exists_prop] at hl
        obtain ⟨w, hw, hw'⟩ := hl
        refine Or.inr fun z hz hz' => ?_
        obtain ⟨v, hv, hvp, hvq⟩ := mix w hw z hz
        exact h v hv ⟨hvp.mpr hw', hvq.mpr hz'⟩
      · rintro (h | h) w hw hw'
        · exact h w hw hw'.1
        · exact h w hw hw'.2
    rw [hf, ← value_no hne, ← value_no hne, hp, hq]
    cases a <;> cases b <;> decide

/-- The disjunction step of Theorem 18.8 follows by duality on the same product. -/
theorem value_disj (hne : S.Nonempty) (hp : value S p = some a) (hq : value S q = some b)
    (mix : ∀ w ∈ S, ∀ z ∈ S, ∃ v ∈ S, (p v ↔ p w) ∧ (q v ↔ q z)) :
    value S (fun w => p w ∨ q w) = some (a.disj b) := by
  have dual := value_conj hne (value_neg hne hp) (value_neg hne hq) (by
    intro w hw z hz
    obtain ⟨v, hv, h, k⟩ := mix w hw z hz
    exact ⟨v, hv, not_congr h, not_congr k⟩)
  simpa only [Truth.disj_eq_neg_conj_neg, not_and_or, not_not] using value_neg hne dual

end Values

/-- Theorem 18.8. On a nonempty completion fiber, read-once syntax, atomic locality,
exact atomic readings and extension of the product of atomic slot assignments imply
exact strong Kleene evaluation. The proof uses only disjointness between
distinct leaves once atomic completeness is supplied. -/
theorem complete (φ : QF α) {P : Presentation F} (use : α → Set F.Slot)
    (sat : α → World F → Prop) (test : α → Truth)
    (hne : P.Comp.Nonempty) (ho : φ.atoms.Pairwise fun a b => Disjoint (use a) (use b))
    (hl : ∀ a ∈ φ.atoms, ∀ w ∈ P.Comp, ∀ z ∈ P.Comp,
      (∀ i ∈ use a, w.slot i = z.slot i) → (sat a w ↔ sat a z))
    (ha : ∀ a ∈ φ.atoms, value P.Comp (sat a) = some (test a))
    (he : φ.Independent P use) :
    value P.Comp (φ.Holds sat) = some (φ.eval test) := by
  induction φ with
  | atom a => exact ha a List.mem_cons_self
  | neg p ih => exact value_neg hne (ih ho hl ha he)
  | conj p q ihp ihq | disj p q ihp ihq =>
    change (p.conj q).Independent P use at he
    change (p.atoms ++ q.atoms).Pairwise (fun a b => Disjoint (use a) (use b)) at ho
    obtain ⟨hpw, hqw, hd⟩ := List.pairwise_append.mp ho
    have dis := disjoint_slots (p := p) (q := q) (use := use) hd
    have mix := he.combine (sat := sat) dis hl
    obtain ⟨hep, heq⟩ := he.factors dis hne
    simp only [atoms, List.mem_append, or_imp, forall_and] at hl ha
    have hp := ihp hpw hl.1 ha.1 hep
    have hq := ihq hqw hl.2 ha.2 heq
    first
    | exact value_conj hne hp hq mix
    | exact value_disj hne hp hq mix

/-- With explicit finite lists of slot occurrences the no-repetition test
implies the separation required by Theorem 18.8. -/
theorem disjoint_of_nodup (φ : QF α) (use : α → List β)
    (h : (φ.atoms.flatMap use).Nodup) :
    φ.atoms.Pairwise fun a b => Disjoint {i | i ∈ use a} {i | i ∈ use b} :=
  (List.nodup_flatMap.mp h).2.imp fun hd => Set.disjoint_left.mpr fun _ ha hb => hd ha hb

end QF
end SHIGURE.Observation
