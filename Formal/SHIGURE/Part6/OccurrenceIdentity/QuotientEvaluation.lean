import Formal.SHIGURE.Part6.OccurrenceIdentity.QuotientModel
import Formal.SHIGURE.Part6.OccurrenceIdentity.GraphReadings

/-! # Term and formula evaluation in Theorem 17.6

## Implementation notes

Reflection of term evaluation lifts a result to *some* source value. Asking for
a prescribed representative would imply reflection of occurrence equality even
for the variable term. The proof first uses only Chapter 1 structure maps and
domain reflection, so operation applications need no extra graph observations.
-/

namespace SHIGURE

universe u v

variable {σ : Signature.{u}} {A B : Structure σ} {Γ : List σ.SortType} {s : σ.SortType}

namespace StructureMap

variable (f : StructureMap A B) (hf : f.ReflectsDomains)

include hf

/-- A mapped operation input with an output has a source output in the same fiber.
This is the application step of the term induction in Theorem 17.6. -/
theorem lift_graph_value (op : Operation σ) (xs : Assignment A.carrier op.arity.inputs)
    {y} (hy : B.Graph op (xs.map f.onSort) y) :
    ∃ x, A.Graph op xs x ∧ f.onSort _ x = y := by
  have hx : ∃ x, A.Graph op xs x := by
    cases op with
    | total g => exact ⟨_, (A.graph_total_iff g _ _).mpr rfl⟩
    | quantity q => exact ⟨_, (A.graph_quantity_iff q _ _).mpr rfl⟩
    | partialOp p =>
      have hx := hf p xs ((B.graph_partial_iff p _ _).mp hy).1
      exact ⟨_, (A.graph_partial_iff p _ _).mpr ⟨hx, rfl⟩⟩
  obtain ⟨x, gx⟩ := hx
  exact ⟨x, gx, B.graph_rightUnique op (f.map_graph op xs x gx) hy⟩

/-- Theorem 17.6, the result of any term at a mapped assignment comes from an
actual evaluation. Strict binding lifts its initializer before its body. -/
theorem lift_evaluates (t : Term σ Γ s) (e : Assignment A.carrier Γ) {y}
    (hy : t.Evaluates B (e.map f.onSort) y) :
    ∃ x, t.Evaluates A e x ∧ f.onSort s x = y := by
  induction t with
  | var i => exact ⟨e i, rfl, hy⟩
  | app op terms ih =>
    obtain ⟨ys, hys, gy⟩ := (Term.evaluates_app_iff op terms B _ _).mp hy
    have lift := fun {r} (i : Var op.arity.inputs r) => ih i e (hys i)
    let xs : Assignment A.carrier op.arity.inputs := ⟨fun i => (lift i).choose⟩
    have he : xs.map f.onSort = ys := Assignment.ext fun i => (lift i).choose_spec.2
    obtain ⟨x, gx, eq⟩ := f.lift_graph_value hf op xs (he.symm ▸ gy)
    exact ⟨x, ⟨xs, fun i => (lift i).choose_spec.1, gx⟩, eq⟩
  | letBind init body hi hb =>
    obtain ⟨b, hinit, hbody⟩ := (Term.evaluates_let_iff init body B _ _).mp hy
    obtain ⟨a, ha, rfl⟩ := hi e hinit
    rw [← Assignment.map_cons] at hbody
    obtain ⟨x, hx, eq⟩ := hb (.cons a e) hbody
    exact ⟨x, ⟨a, ha, hx⟩, eq⟩

end StructureMap

namespace Occurrence.Complete

variable {D : Complete A} {θ : ∀ s, Setoid (A.carrier s)}
  (h : D.vocabulary.Sound D.system θ)

include h

/-- Theorem 17.6, term values in the quotient are exactly the projected values. -/
theorem quotient_evaluates_iff (t : Term σ Γ s) (e : Assignment A.carrier Γ)
    (y : Quotient (θ s)) :
    t.Evaluates (quotientModel A θ) (project θ e) y ↔
      ∃ x, t.Evaluates A e x ∧ Quotient.mk (θ s) x = y := by
  constructor
  · exact (quotientMap h).lift_evaluates (reflects_domains h) t e
  · rintro ⟨x, hx, rfl⟩
    exact (quotientMap h).evaluates_map t e x hx

/-- Theorem 17.6, including undefined terms and empty sorts. -/
theorem quotient_term_domain_iff (t : Term σ Γ s) (e : Assignment A.carrier Γ) :
    project θ e ∈ t.domain (quotientModel A θ) ↔ e ∈ t.domain A := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, _⟩ := (quotient_evaluates_iff h t e y).mp hy
    exact ⟨x, hx⟩
  · exact (quotientMap h).mem_domain_map t e

/-- Theorem 17.6 as equality of the Chapter 1 partial evaluators. -/
theorem quotient_eval (t : Term σ Γ s) (e : Assignment A.carrier Γ) :
    t.eval (quotientModel A θ) (project θ e) =
      (t.eval A e).map (Quotient.mk (θ s)) := by
  apply Part.ext
  intro y
  simp only [Term.mem_eval_iff, Part.mem_map_iff, quotient_evaluates_iff h]

/-- Equality needs either fixed values or the optional coordinate observations
of Theorem 17.6. -/
theorem quotient_eq_iff (hs : s ∈ D.fixed ∨ D.EqRead s) (x y : A.carrier s) :
    Quotient.mk (θ s) x = Quotient.mk (θ s) y ↔ x = y :=
  (hs.elim (h.1.2.2.1 s) (quotient_injective h s)).eq_iff

/-- Equality of terms only compares their common output sort. The graph
expansions internal to Chapter 1 term equality need no extra observations. -/
theorem quotient_termEq_iff (hs : s ∈ D.fixed ∨ D.EqRead s)
    (t u : Term σ Γ s) (e : Assignment A.carrier Γ) :
    (Formula.termEq t u).Holds (quotientModel A θ) (project θ e) ↔
      (Formula.termEq t u).Holds A e := by
  refine ⟨?_, (quotientMap h).holds_map _ e⟩
  simp only [Formula.holds_termEq, Term.mem_eval_iff, quotient_evaluates_iff h]
  rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, he⟩
  exact ⟨x, hx, (quotient_eq_iff h hs y x).mp he ▸ hy⟩

omit h in
/-- Argument binding in Chapter 1 joins the evaluated tuple and the free assignment. -/
private theorem project_append {Λ : List σ.SortType} (xs : Assignment A.carrier Λ)
    (e : Assignment A.carrier Γ) :
    project θ (xs.append e) = (project θ xs).append (project θ e) := by
  induction Λ with
  | nil => rfl
  | cons s Λ ih =>
    change project θ (.cons xs.head (xs.tail.append e)) =
      .cons (Quotient.mk (θ s) xs.head) ((project θ xs.tail).append (project θ e))
    rw [← ih xs.tail]
    exact Assignment.map_cons (fun s => Quotient.mk (θ s)) xs.head (xs.tail.append e)

/-- The argument-tuple step of Theorem 17.6. This applies to all three Chapter 1
expansions for relations, domains and graph membership with term arguments. -/
theorem quotient_arguments_iff {Λ : List σ.SortType}
    (terms : ∀ {s}, Var Λ s → Term σ Γ s) (e : Assignment A.carrier Γ)
    (P : Assignment A.carrier (Λ ++ Γ) → Prop)
    (Q : Assignment (quotientModel A θ).carrier (Λ ++ Γ) → Prop)
    (ih : ∀ x, Q (project θ x) ↔ P x) :
    (∃ ys : Assignment (quotientModel A θ).carrier Λ,
      (∀ {s} (i : Var Λ s), ys i ∈ (terms i).eval (quotientModel A θ) (project θ e)) ∧
      Q (ys.append (project θ e))) ↔
    ∃ xs : Assignment A.carrier Λ,
      (∀ {s} (i : Var Λ s), xs i ∈ (terms i).eval A e) ∧ P (xs.append e) := by
  simp only [Term.mem_eval_iff, quotient_evaluates_iff h]
  constructor
  · rintro ⟨ys, hy, hq⟩
    let xs : Assignment A.carrier Λ := ⟨fun i => (hy i).choose⟩
    have he : project θ xs = ys := Assignment.ext fun i => (hy i).choose_spec.2
    refine ⟨xs, fun i => (hy i).choose_spec.1, (ih _).mp ?_⟩
    rw [project_append, he]
    exact hq
  · rintro ⟨xs, hx, hp⟩
    refine ⟨project θ xs, fun i => ⟨xs i, hx i, rfl⟩, ?_⟩
    rw [← project_append]
    exact (ih _).mpr hp

omit h

/-- A reading of a Chapter 1 formula as in Setting 17.5.

Implementation notes: the index is the actual formula. A label in `I s`
specifies the range of an explicit existential. With empty label types one
obtains quantifier-free readings. The `args`, `defined` and `termEq` cases keep
the internal witnesses of term expansions separate from explicit quantifiers.
Restricting those witnesses would change strict term evaluation. -/
inductive Reading (D : Complete A) (I : σ.SortType → Type v) :
    {Γ : List σ.SortType} → Formula σ Γ → Type (max u v)
  | eq {Γ s} (x y : Var Γ s) (hr : s ∈ D.fixed ∨ D.EqRead s) :
      Reading D I (.atom (.eq x y))
  | rel {Γ} (r : σ.Rel) (ρ : Renaming (σ.relInputs r) Γ) : Reading D I (.atom (.rel r ρ))
  | domain {Γ} (p : σ.Partial) (ρ : Renaming (σ.partialArity p).inputs Γ) :
      Reading D I (.atom (.domain p ρ))
  | graph {Γ} (op : Operation σ) (ρ : Renaming op.arity.inputs Γ)
      (y : Var Γ op.arity.output) (hr : D.GraphRead op) : Reading D I (.atom (.graph op ρ y))
  | defined {Γ s} (t : Term σ Γ s) : Reading D I t.defined
  | termEq {Γ s} (t u : Term σ Γ s) (hr : s ∈ D.fixed ∨ D.EqRead s) :
      Reading D I (Formula.termEq t u)
  | args {Γ} (Λ : List σ.SortType) (terms : ∀ {s}, Var Λ s → Term σ Γ s)
      {p : Formula σ (Λ ++ Γ)} (body : Reading D I p) :
      Reading D I (Formula.bindArguments Λ terms p)
  | truth {Γ} : Reading D I (Formula.truth (Γ := Γ))
  | falsehood {Γ} : Reading D I (Formula.falsehood (Γ := Γ))
  | conj {Γ} {p q : Formula σ Γ} : Reading D I p → Reading D I q → Reading D I (p.conj q)
  | disj {Γ} {p q : Formula σ Γ} : Reading D I p → Reading D I q → Reading D I (p.disj q)
  | ex {Γ s} (i : I s) {p : Formula σ (s :: Γ)} : Reading D I p → Reading D I p.ex

variable {I : σ.SortType → Type v} {p : Formula σ Γ}

/-- A relation with strict term arguments uses only the relation readings of Setting 17.5. -/
def Reading.termRel (r : σ.Rel) (terms : ∀ {s}, Var (σ.relInputs r) s → Term σ Γ s) :
    Reading D I (Formula.termRel r terms) :=
  .args _ terms (.rel r (Var.inLeft Γ))

/-- A domain with strict term arguments needs no extra graph observations. -/
def Reading.termDomain (p : σ.Partial)
    (terms : ∀ {s}, Var (σ.partialArity p).inputs s → Term σ Γ s) :
    Reading D I (Formula.termDomain p terms) :=
  .args _ terms (.domain p (Var.inLeft Γ))

/-- Graph membership with strict term arguments only observes the outer operation. -/
def Reading.termGraph (op : Operation σ) (terms : ∀ {s}, Var op.arity.inputs s → Term σ Γ s)
    (out : Term σ Γ op.arity.output) (hr : D.GraphRead op) :
    Reading D I (Formula.termGraph op terms out) :=
  .args (op.arity.output :: op.arity.inputs) (Term.argsCons out terms)
    (.graph op (fun i => (Var.there i).inLeft Γ) (Var.here.inLeft Γ) hr)

/-- Setting 17.5 with designated ranges. Labels allow two quantifiers of the
same sort to range over different subsets. -/
def Reading.holdsIn (B : Structure σ) (R : ∀ s, I s → Set (B.carrier s)) :
    {Γ : List σ.SortType} → {p : Formula σ Γ} → Reading D I p → Assignment B.carrier Γ → Prop
  | _, _, .eq x y _, e => e x = e y
  | _, _, .rel r ρ, e => e.pull ρ ∈ B.relation r
  | _, _, .domain p ρ, e => e.pull ρ ∈ B.partialDomain p
  | _, _, .graph op ρ y _, e => B.Graph op (e.pull ρ) (e y)
  | _, _, .defined t, e => e ∈ t.domain B
  | _, _, .termEq t u _, e => (Formula.termEq t u).Holds B e
  | _, _, .args Λ terms b, e =>
    ∃ xs : Assignment B.carrier Λ,
      (∀ {s} (i : Var Λ s), xs i ∈ (terms i).eval B e) ∧ b.holdsIn B R (xs.append e)
  | _, _, .truth, _ => True
  | _, _, .falsehood, _ => False
  | _, _, .conj a b, e => a.holdsIn B R e ∧ b.holdsIn B R e
  | _, _, .disj a b, e => a.holdsIn B R e ∨ b.holdsIn B R e
  | _, _, .ex i b, e => ∃ x ∈ R _ i, b.holdsIn B R (.cons x e)

/-- The full-range interpretation agrees with the original Chapter 1 semantics. -/
theorem Reading.holdsIn_univ (r : Reading D I p) (B : Structure σ)
    (e : Assignment B.carrier Γ) : r.holdsIn B (fun _ _ => Set.univ) e ↔ p.Holds B e := by
  induction r with
  | defined t => exact (t.holds_defined B e).symm
  | args Λ terms b ih => simp only [holdsIn, Formula.holds_bindArguments, ih]
  | conj a b ha hb => exact and_congr (ha e) (hb e)
  | disj a b ha hb => exact or_congr (ha e) (hb e)
  | ex i b ih => simp only [holdsIn, Set.mem_univ, true_and, Formula.holds_ex, ih]
  | _ => exact Iff.rfl

/-- Projection commutes with the assignment extension of a quantified witness. -/
private theorem project_cons (θ : ∀ s, Setoid (A.carrier s)) (x : A.carrier s)
    (e : Assignment A.carrier Γ) :
    project θ (.cons x e) = .cons (Quotient.mk (θ s) x) (project θ e) :=
  Assignment.map_cons (fun s => Quotient.mk (θ s)) x e

include h

/-- Theorem 17.6 for formulas with separately specified quantifier ranges.
The range map preserves witnesses and its surjectivity lifts each quotient witness. -/
theorem quotient_holdsIn_iff (r : Reading D I p)
    (R : ∀ s, I s → Set (A.carrier s)) (T : ∀ s, I s → Set (Quotient (θ s)))
    (maps : ∀ s i, Set.MapsTo (Quotient.mk (θ s)) (R s i) (T s i))
    (covers : ∀ s i, Set.SurjOn (Quotient.mk (θ s)) (R s i) (T s i))
    (e : Assignment A.carrier Γ) :
    r.holdsIn (quotientModel A θ) T (project θ e) ↔ r.holdsIn A R e := by
  induction r with
  | eq x y hr => exact quotient_eq_iff h hr (e x) (e y)
  | rel r ρ => exact quotient_relation_iff h r (e.pull ρ)
  | domain p ρ => exact quotient_domain_iff h p (e.pull ρ)
  | graph op ρ y hr => exact quotient_graph_iff h op hr (e.pull ρ) (e y)
  | defined t => exact quotient_term_domain_iff h t e
  | termEq t u hr => exact quotient_termEq_iff h hr t u e
  | args Λ terms b ih =>
    exact quotient_arguments_iff h terms e (b.holdsIn A R) (b.holdsIn (quotientModel A θ) T) ih
  | truth | falsehood => exact Iff.rfl
  | conj a b ha hb => exact and_congr (ha e) (hb e)
  | disj a b ha hb => exact or_congr (ha e) (hb e)
  | ex i b ih =>
    constructor
    · rintro ⟨y, hy, hb⟩
      obtain ⟨x, hx, rfl⟩ := covers _ i hy
      refine ⟨x, hx, (ih _).mp ?_⟩
      rw [project_cons]
      exact hb
    · rintro ⟨x, hx, hb⟩
      refine ⟨_, maps _ i hx, ?_⟩
      rw [← project_cons]
      exact (ih _).mpr hb

/-- Theorem 17.6 for Chapter 1 formulas, including the quantifier-free case
with empty label types. All full ranges are covered by the quotient projection. -/
theorem quotient_holds_iff (r : Reading D I p) (e : Assignment A.carrier Γ) :
    p.Holds (quotientModel A θ) (project θ e) ↔ p.Holds A e := by
  rw [← r.holdsIn_univ, ← r.holdsIn_univ A]
  exact quotient_holdsIn_iff h r _ _ (fun _ _ _ _ => Set.mem_univ _)
    (fun _ _ y _ => ⟨Quotient.out y, Set.mem_univ _, Quotient.out_eq y⟩) e

end Occurrence.Complete
end SHIGURE
