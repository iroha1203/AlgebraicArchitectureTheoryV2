import Formal.SHIGURE.Part6.PartialPresentations.Kleene

/-! # The positive fragment of Construction 18.5

## Implementation notes

The embedding preserves the typed context of Definition 1.4 and takes
each argument position to a variable term. This keeps repeated variables
and existential binders in place. Expanding the syntax into a predicate
on worlds would lose the occurrences needed by compositional evaluation.
The comparison concerns classical satisfaction, since expanding a term
into a graph formula can change how much a three-valued evaluation detects.
-/

namespace SHIGURE.Observation

universe u
variable {σ : Signature.{u}} {F : Frame σ} {Γ Δ : List σ.SortType}

/-- API for the variable tuples in Construction 18.5. Their graph witness
at any input is exactly the assignment selected by the Part 1 renaming. -/
theorem Arguments.evaluates_vars_iff (ρ : Renaming Δ Γ) (w : World F)
    (γ : Assignment F.carrier Γ) (x : Assignment F.carrier Δ) :
    Arguments.Evaluates (fun i => .var (ρ i)) w γ x ↔ γ.pull ρ = x := by
  constructor
  · intro h
    exact Assignment.ext fun i => (Term.evaluates_var_iff (ρ i) w.model γ (x i)).mp (h i)
  · rintro rfl
    exact fun _ => rfl

namespace TermAtom

/-- Construction 18.5 embeds each atomic test of Definition 1.4 by reading
the input variables, including the output variable of a graph. -/
def ofAtomic : Atomic σ Γ → TermAtom σ Γ
  | .eq i j => .eq (.var i) (.var j)
  | .rel r ρ => .rel r (fun i => .var (ρ i))
  | .domain p ρ => .domain p (fun i => .var (ρ i))
  | .graph e ρ j => .graph e (fun i => .var (ρ i)) (.var j)

/-- API for `ofAtomic`. Eliminating the variable witnesses recovers the
Part 1 interpretation in every world, without assumptions on its tables. -/
theorem holds_ofAtomic_iff (a : Atomic σ Γ) (w : World F) (γ : Assignment F.carrier Γ) :
    (ofAtomic a).Holds w γ ↔ a.Holds w.model γ := by
  cases a with
  | eq i j =>
    change (∃ x, γ i = x ∧ ∃ y, γ j = y ∧ x = y) ↔ γ i = γ j
    simp only [exists_eq_left']
  | rel r ρ =>
    change (∃ x, Arguments.Evaluates (fun i => .var (ρ i)) w γ x ∧
      x ∈ w.model.relation r) ↔ γ.pull ρ ∈ w.model.relation r
    simp only [Arguments.evaluates_vars_iff, exists_eq_left']
  | domain p ρ =>
    change (∃ x, Arguments.Evaluates (fun i => .var (ρ i)) w γ x ∧
      x ∈ w.model.partialDomain p) ↔ γ.pull ρ ∈ w.model.partialDomain p
    simp only [Arguments.evaluates_vars_iff, exists_eq_left']
  | graph e ρ j =>
    change (∃ x, Arguments.Evaluates (fun i => .var (ρ i)) w γ x ∧
      ∃ y, γ j = y ∧ w.model.Graph e x y) ↔ w.model.Graph e (γ.pull ρ) (γ j)
    simp only [Arguments.evaluates_vars_iff, exists_eq_left']

end TermAtom

namespace KFormula

/-- Construction 18.5 preserves all positive connectives of Definition 1.4
and the sort of every existential witness. -/
def ofFormula : {Γ : List σ.SortType} → Formula σ Γ → KFormula σ Γ
  | _, .atom a => .atom (.ofAtomic a)
  | _, .truth => .truth
  | _, .falsehood => .falsehood
  | _, .conj p q => .conj (ofFormula p) (ofFormula q)
  | _, .disj p q => .disj (ofFormula p) (ofFormula q)
  | _, .ex p => .ex (ofFormula p)

/-- Comparison for Construction 18.5. Classical satisfaction restricts to
Part 1 satisfaction on every assignment, including over empty sorts. -/
theorem holds_ofFormula_iff (p : Formula σ Γ) (w : World F) (γ : Assignment F.carrier Γ) :
    (ofFormula p).Holds w γ ↔ p.Holds w.model γ := by
  induction p with
  | atom a => exact TermAtom.holds_ofAtomic_iff a w γ
  | truth | falsehood => exact Iff.rfl
  | conj _ _ hp hq => exact and_congr (hp γ) (hq γ)
  | disj _ _ hp hq => exact or_congr (hp γ) (hq γ)
  | ex _ ih => exact exists_congr fun x => ih (.cons x γ)

/-- Theorem 18.6 for Part 1 formulas. On a nonempty completion family,
a conclusive record evaluation computes (18.2) for the original formula. -/
theorem sound_records_ofFormula (p : Formula σ Γ) {P : Presentation F} (hc : P.Comp.Nonempty)
    (γ : Assignment F.carrier Γ) (h : (ofFormula p).eval P.readings γ ≠ .unknown) :
    value P.Comp (fun w => p.Holds w.model γ) = some ((ofFormula p).eval P.readings γ) := by
  simpa only [holds_ofFormula_iff] using (ofFormula p).sound_records hc γ h

end KFormula
end SHIGURE.Observation
