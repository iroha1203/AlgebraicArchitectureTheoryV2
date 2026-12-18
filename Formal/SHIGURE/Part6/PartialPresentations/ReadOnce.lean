import Formal.SHIGURE.Part6.PartialPresentations.Kleene
import Formal.SHIGURE.Part6.PartialPresentations.Independent

/-! # Read-once completeness on the language of Construction 18.5

## Implementation notes

The leaves can be indexed by occurrences, so even identical atomic
expressions need not share a label. Supports can be infinite. Finite lists
of slot occurrences supply an alternative read-once test.
-/

namespace SHIGURE.Observation.QF

universe u v
variable {σ : Signature.{u}} {F : Frame σ} {Γ : List σ.SortType} {α : Type v}

/-- Interpret a quantifier-free tree by its term atoms. -/
def formula (φ : QF α) (leaf : α → TermAtom σ Γ) : KFormula σ Γ :=
  match φ with
  | .atom a => .atom (leaf a)
  | .neg p => .neg (p.formula leaf)
  | .conj p q => .conj (p.formula leaf) (q.formula leaf)
  | .disj p q => .disj (p.formula leaf) (q.formula leaf)

/-- The embedding preserves truth in each completed structure. -/
theorem holds_formula (φ : QF α) (leaf : α → TermAtom σ Γ) (w : World F)
    (γ : Assignment F.carrier Γ) :
    (φ.formula leaf).Holds w γ ↔ φ.Holds (fun i z => (leaf i).Holds z γ) w := by
  induction φ with
  | atom => rfl
  | neg p ih => exact not_congr ih
  | conj p q hp hq => exact and_congr hp hq
  | disj p q hp hq => exact or_congr hp hq

/-- The embedding also preserves the strong Kleene computation. -/
theorem eval_formula (φ : QF α) (leaf : α → TermAtom σ Γ) (d : Readings F)
    (γ : Assignment F.carrier Γ) :
    (φ.formula leaf).eval d γ = φ.eval (fun i => (leaf i).eval d γ) := by
  induction φ with
  | atom => rfl
  | neg p ih => exact congrArg Truth.neg ih
  | conj p q hp hq => exact congrArg₂ Truth.conj hp hq
  | disj p q hp hq => exact congrArg₂ Truth.disj hp hq

/-- Theorem 18.8 applied to the actual recorded observations of the presentation. -/
theorem complete_records (φ : QF α) {P : Presentation F} (leaf : α → TermAtom σ Γ)
    (γ : Assignment F.carrier Γ) (use : α → Set F.Slot)
    (hne : P.Comp.Nonempty) (ho : φ.atoms.Pairwise fun a b => Disjoint (use a) (use b))
    (hl : ∀ a ∈ φ.atoms, ∀ w ∈ P.Comp, ∀ z ∈ P.Comp,
      (∀ i ∈ use a, w.slot i = z.slot i) → ((leaf a).Holds w γ ↔ (leaf a).Holds z γ))
    (ha : ∀ a ∈ φ.atoms, value P.Comp (fun w => (leaf a).Holds w γ) =
      some ((leaf a).eval P.readings γ))
    (he : φ.Independent P use) :
    value P.Comp (fun w => (φ.formula leaf).Holds w γ) =
      some ((φ.formula leaf).eval P.readings γ) := by
  simp only [holds_formula, eval_formula]
  exact φ.complete use _ _ hne ho hl ha he

/-- Finite occurrence lists without repetition suffice for the recorded version. -/
theorem complete_records_list (φ : QF α) {P : Presentation F} (leaf : α → TermAtom σ Γ)
    (γ : Assignment F.carrier Γ) (use : α → List F.Slot)
    (hne : P.Comp.Nonempty) (ho : (φ.atoms.flatMap use).Nodup)
    (hl : ∀ a ∈ φ.atoms, ∀ w ∈ P.Comp, ∀ z ∈ P.Comp,
      (∀ i ∈ use a, w.slot i = z.slot i) → ((leaf a).Holds w γ ↔ (leaf a).Holds z γ))
    (ha : ∀ a ∈ φ.atoms, value P.Comp (fun w => (leaf a).Holds w γ) =
      some ((leaf a).eval P.readings γ))
    (he : φ.Independent P (fun a => {i | i ∈ use a})) :
    value P.Comp (fun w => (φ.formula leaf).Holds w γ) =
      some ((φ.formula leaf).eval P.readings γ) :=
  φ.complete_records leaf γ (fun a => {i | i ∈ use a}) hne (φ.disjoint_of_nodup use ho) hl ha he

end SHIGURE.Observation.QF
