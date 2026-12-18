import Formal.SHIGURE.Part6.PartialPresentations.ArgumentEstimates

/-! # Strict terms and preservation of definite evaluations (§18.2)

## Implementation notes

Use the term syntax of Part 1, including its binder. A let substitutes
only a known value, even when the body ignores the bound variable.
Operation applications first collect all their argument states. Both
rules then use the same strict sequencing operation, whose soundness
uses uniqueness of the classical intermediate value.
-/

namespace SHIGURE.Observation

universe u
variable {α β : Type u} {σ : Signature.{u}} {F : Frame σ}

/-- Strict sequencing without correlations between different occurrences. -/
def Estimate.bind (v : Estimate α) (f : α → Estimate β) : Estimate β :=
  match v with
  | .known x => f x
  | .undefined => .undefined
  | .unknown => .unknown

/-- Soundness of strict sequencing for a functional intermediate result. -/
theorem Estimate.correct_bind {v : Estimate α} {f : α → Estimate β}
    {p : α → Prop} {q : α → β → Prop}
    (hv : v.Correct p) (unique : ∀ x y, p x → p y → x = y)
    (hf : ∀ x, (f x).Correct (q x)) :
    (v.bind f).Correct (fun y => ∃ x, p x ∧ q x y) := by
  cases v with
  | unknown => exact unknown_correct _
  | undefined =>
    apply (undefined_iff _).mpr
    rintro y ⟨x, hx, _⟩
    exact hv.2 rfl _ hx
  | known x =>
    have hx := hv.1 x rfl
    refine ⟨fun y hy => ⟨x, hx, (hf x).1 y hy⟩, ?_⟩
    rintro h y ⟨z, hz, eq⟩
    cases unique x z hx hz
    exact (hf x).2 h _ eq

namespace Readings

variable (d : Readings F) {Γ : List σ.SortType} {s : σ.SortType}

/-- Construction 18.5 on all Part 1 terms. -/
noncomputable def term : {Γ : List σ.SortType} → {s : σ.SortType} →
    Term σ Γ s → Assignment F.carrier Γ → Estimate (F.carrier s)
  | _, _, .var i, γ => .known (γ i)
  | _, _, .app e ts, γ => (Estimates.collect (fun i => term (ts i) γ)).bind (d.output e)
  | _, _, .letBind t b, γ => (term t γ).bind fun x => term b (.cons x γ)

/-- Evaluate on the original input for each argument position. -/
theorem term_app (e : Operation σ) (ts : ∀ {s}, Var e.arity.inputs s → Term σ Γ s)
    (γ : Assignment F.carrier Γ) :
    d.term (.app e ts) γ =
      (Estimates.collect (fun i => d.term (ts i) γ)).bind (d.output e) := rfl

/-- Strict binding substitutes a known value before evaluating the body. -/
theorem term_let {r : σ.SortType} (t : Term σ Γ s) (b : Term σ (s :: Γ) r)
    (γ : Assignment F.carrier Γ) :
    d.term (.letBind t b) γ = (d.term t γ).bind fun x => d.term b (.cons x γ) := rfl

variable {d} {w : World F}

/-- Term induction in Theorem 18.6, simultaneously for known outputs and undefinedness. -/
theorem Agrees.term (h : d.Agrees w) (t : Term σ Γ s) (γ : Assignment F.carrier Γ) :
    (d.term t γ).Correct (t.Evaluates w.model γ) := by
  induction t with
  | var i => exact (Estimate.known_iff _ _).mpr rfl
  | app e ts ih =>
    rw [term_app]
    apply Estimate.correct_bind
      (p := fun x => ∀ {s} (i : Var e.arity.inputs s), (ts i).Evaluates w.model γ (x i))
      (q := w.model.Graph e)
    · exact Estimates.correct _ (fun i => (ts i).Evaluates w.model γ) (fun i => ih i γ)
    · intro x y hx hy
      exact Assignment.ext fun i => Term.evaluates_unique w.model (ts i) γ (hx i) (hy i)
    · exact h.output e
  | letBind t body ht hb =>
    rw [term_let]
    exact Estimate.correct_bind (q := fun x => body.Evaluates w.model (.cons x γ))
      (ht γ) (fun _ _ => Term.evaluates_unique w.model t γ) (fun x => hb (.cons x γ))

end Readings
end SHIGURE.Observation
