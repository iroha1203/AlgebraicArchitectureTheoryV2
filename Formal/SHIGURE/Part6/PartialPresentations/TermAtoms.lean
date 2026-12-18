import Formal.SHIGURE.Part6.PartialPresentations.AtomicTests

/-! # Graph expansion and strong Kleene evaluation of atomic formulas

## Implementation notes

The variables in the atomic syntax of Part 1 can now be filled by
arbitrary Part 1 terms. The classical side binds their graph witnesses
before checking the atom. This accounts for the false result at an
undefined argument, including an undefined output term in a graph test.
-/

namespace SHIGURE.Observation

universe u
variable {σ : Signature.{u}} {F : Frame σ} {Γ Δ : List σ.SortType}

/-- A typed list of terms for the inputs of an atom. -/
abbrev Arguments (σ : Signature.{u}) (Γ Δ : List σ.SortType) :=
  ∀ {s}, Var Δ s → Term σ Γ s

/-- Graph expansion of a tuple of terms. -/
def Arguments.Evaluates (ts : Arguments σ Γ Δ) (w : World F) (γ : Assignment F.carrier Γ)
    (x : Assignment F.carrier Δ) : Prop :=
  ∀ {s} (i : Var Δ s), (ts i).Evaluates w.model γ (x i)

/-- Each successful tuple evaluation is unique by Part 1. -/
theorem Arguments.unique (ts : Arguments σ Γ Δ) (w : World F) (γ : Assignment F.carrier Γ)
    (x y : Assignment F.carrier Δ) (hx : Arguments.Evaluates ts w γ x)
    (hy : Arguments.Evaluates ts w γ y) : x = y :=
  Assignment.ext fun i => Term.evaluates_unique w.model (ts i) γ (hx i) (hy i)

/-- The three-valued tuple lookup used by all relation-like atoms. -/
noncomputable def Readings.args (d : Readings F) (ts : Arguments σ Γ Δ)
    (γ : Assignment F.carrier Γ) : Estimate (Assignment F.carrier Δ) :=
  Estimates.collect fun i => d.term (ts i) γ

/-- The tuple lookup preserves values and definite failures. -/
theorem Readings.Agrees.args {d : Readings F} {w : World F} (h : d.Agrees w)
    (ts : Arguments σ Γ Δ) (γ : Assignment F.carrier Γ) :
    (d.args ts γ).Correct (Arguments.Evaluates ts w γ) :=
  Estimates.correct (fun i => d.term (ts i) γ) (fun i => (ts i).Evaluates w.model γ)
    (fun i => h.term (ts i) γ)

/-- Equality, relation and graph membership, a domain test and term definedness. -/
inductive TermAtom (σ : Signature.{u}) (Γ : List σ.SortType)
  | eq {s} (t r : Term σ Γ s)
  | rel (r : σ.Rel) (ts : Arguments σ Γ (σ.relInputs r))
  | graph (e : Operation σ) (ts : Arguments σ Γ e.arity.inputs) (t : Term σ Γ e.arity.output)
  | domain (p : σ.Partial) (ts : Arguments σ Γ (σ.partialArity p).inputs)
  | defined {s} (t : Term σ Γ s)

namespace TermAtom

/-- Classical interpretation by graph witnesses, following Definition 1.4. -/
def Holds (a : TermAtom σ Γ) (w : World F) (γ : Assignment F.carrier Γ) : Prop :=
  match a with
  | .eq t r => ∃ x, t.Evaluates w.model γ x ∧ ∃ y, r.Evaluates w.model γ y ∧ x = y
  | .rel r ts => ∃ x, Arguments.Evaluates ts w γ x ∧ x ∈ w.model.relation r
  | .graph e ts t =>
    ∃ x, Arguments.Evaluates ts w γ x ∧ ∃ y, t.Evaluates w.model γ y ∧ w.model.Graph e x y
  | .domain p ts => ∃ x, Arguments.Evaluates ts w γ x ∧ x ∈ w.model.partialDomain p
  | .defined t => ∃ x, t.Evaluates w.model γ x

/-- Construction 18.5 on atoms, inspecting actual tuples only when known. -/
noncomputable def eval (a : TermAtom σ Γ) (d : Readings F) (γ : Assignment F.carrier Γ) : Truth :=
  match a with
  | .eq t r => (d.term t γ).pair (d.term r γ) Estimate.equal
  | .rel r ts => (d.args ts γ).test (d.rel r)
  | .graph e ts t => (d.args ts γ).pair (d.term t γ) (d.graph e)
  | .domain p ts => (d.args ts γ).test (d.domain p)
  | .defined t => (d.term t γ).test fun _ => .yes

/-- Every atomic clause respects the classical expansion in each completion. -/
theorem sound (a : TermAtom σ Γ) {w : World F} {d : Readings F} (h : d.Agrees w)
    (γ : Assignment F.carrier Γ) : (a.eval d γ).Allows (a.Holds w γ) := by
  have unique {s} (t : Term σ Γ s) := fun x y => @Term.evaluates_unique _ _ _ w.model t γ x y
  cases a with
  | eq t r =>
    exact Estimate.pair_sound (r := Eq) (h.term t γ) (unique t)
      (h.term r γ) (unique r) Estimate.equal_allows
  | rel r ts =>
    exact Estimate.test_sound (q := fun x => x ∈ w.model.relation r)
      (h.args ts γ) (Arguments.unique ts w γ) (h.rel r)
  | graph e ts t =>
    exact Estimate.pair_sound (r := w.model.Graph e)
      (h.args ts γ) (Arguments.unique ts w γ) (h.term t γ) (unique t) (h.graph e)
  | domain p ts =>
    exact Estimate.test_sound (q := fun x => x ∈ w.model.partialDomain p)
      (h.args ts γ) (Arguments.unique ts w γ) (h.domain p)
  | defined t =>
    simpa only [eval, Holds, and_true] using
      Estimate.test_sound (f := fun _ => .yes) (q := fun _ => True)
        (h.term t γ) (unique t) (fun _ => trivial)

end TermAtom
end SHIGURE.Observation
