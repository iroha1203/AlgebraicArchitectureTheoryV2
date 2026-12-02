import Formal.SHIGURE.Part2.Realizations.StructureRules
import Formal.SHIGURE.Part1.SyntacticComparison

/-!
# Graphs of the written translation terms on generalized tuples

In Construction 7.5 a term on the right-hand side is evaluated at the declared
arguments of the target. The computation below follows the Part I syntax on
tuples of generalized points. Each application uses the specified primitive
arrow, or the specified partial domain and its value on the same lift.

## Implementation notes

A tuple can be assembled in the mode even when projecting an input object
onto one of its positions would fail. Consequently variables and binders act
on assignments of probe arrows. Representability on the ambient input is a
separate property of an individual written term. The probe hom universe can
differ from the universe of the Part I signature.
-/

open CategoryTheory

universe u v w o h d hp dp

namespace SHIGURE.SemanticChanges.ProgramTerm

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type o}
variable {r : StructureRule.{u,v,w,o,h,d} S C O}
variable (tests : StructureInputPoints.{u,v,w,o,hp,dp,h,d} r) (B : O)

/-- A value at one probe is an actual generalized point of the displayed carrier. -/
abbrev ProbeValue (P : tests.Probe) (s : S.SortType) :=
  tests.probe.obj P ⟶ r.view.obj (r.carrier B s)

/-- Assemble the occurrences of an assignment in the mode's chosen input object. -/
def tuple (P : tests.Probe) {Γ : List S.SortType} (xs : Assignment (ProbeValue tests B P) Γ) :
    tests.probe.obj P ⟶ (r.input Γ).obj (r.carrier B) :=
  tests.tuplePoint P Γ (r.carrier B) (fun i => xs i.2)

/-- The primitive graph reads the actual operation; a partial output uses
the same lift that establishes membership in its specified domain. -/
def operationGraph (P : tests.Probe) : (op : Operation S) →
    Assignment (ProbeValue tests B P) op.arity.inputs → ProbeValue tests B P op.arity.output → Prop
  | .total f, xs, y => tuple tests B P xs ≫ r.total B f = y
  | .quantity q, xs, y => tuple tests B P xs ≫ r.quantity B q = y
  | .partialOp p, xs, y =>
    ∃ k : tests.probe.obj P ⟶ (r.domain B p : r.Ambient),
      k ≫ (r.domain B p).arrow = tuple tests B P xs ∧ k ≫ r.partialValue B p = y

/-- The mono for a partial domain makes the lift, and hence the output, unique. -/
theorem operationGraph_unique (P : tests.Probe) (op : Operation S)
    (xs : Assignment (ProbeValue tests B P) op.arity.inputs) {y z}
    (hy : operationGraph tests B P op xs y) (hz : operationGraph tests B P op xs z) : y = z := by
  cases op with
  | total f => exact hy.symm.trans hz
  | quantity q => exact hy.symm.trans hz
  | partialOp p =>
    obtain ⟨k, hk, hky⟩ := hy
    obtain ⟨j, hj, hjz⟩ := hz
    have same : k = j := (cancel_mono (r.domain B p).arrow).mp (hk.trans hj.symm)
    subst j
    exact hky.symm.trans hjz

/-- The graph of the original syntax computed on probe assignments. Application
evaluates every argument and strict binding extends the actual assignment. -/
def evaluates (P : tests.Probe) : {Γ : List S.SortType} → {s : S.SortType} → Term S Γ s →
    Assignment (ProbeValue tests B P) Γ → ProbeValue tests B P s → Prop
  | _, _, .var i, e, y => e i = y
  | _, _, .app op terms, e, y =>
    ∃ xs : Assignment (ProbeValue tests B P) op.arity.inputs,
      (∀ {a} (i : Var op.arity.inputs a), evaluates P (terms i) e (xs i)) ∧
        operationGraph tests B P op xs y
  | _, _, @Term.letBind _ _ a _ init body, e, y =>
    ∃ x : ProbeValue tests B P a, evaluates P init e x ∧ evaluates P body (.cons x e) y

variable {Γ Δ : List S.SortType} {s a : S.SortType}

/-- A probe computation determines at most one generalized output. -/
theorem evaluates_unique (P : tests.Probe) (t : Term S Γ s) :
    ∀ (e : Assignment (ProbeValue tests B P) Γ) {y z},
      evaluates tests B P t e y → evaluates tests B P t e z → y = z := by
  induction t with
  | var i => exact fun _ _ _ hy hz => hy.symm.trans hz
  | app op args ih =>
    intro e y z hy hz
    obtain ⟨xs, hs, hy⟩ := hy
    obtain ⟨xs', hs', hz⟩ := hz
    have he : xs = xs' := Assignment.ext (fun i => ih i e (hs i) (hs' i))
    subst xs'
    exact operationGraph_unique tests B P op xs hy hz
  | letBind init body hi hb =>
    intro e y z hy hz
    obtain ⟨x, hx, hy⟩ := hy
    obtain ⟨x', hx', hz⟩ := hz
    have he : x = x' := hi e hx hx'
    subst x'
    exact hb (.cons x e) hy hz

/-- An application of a named operation to its declared variables gives its
actual primitive graph, also at empty and repeated-sort arities. -/
theorem evaluates_primitive_iff (P : tests.Probe) (op : Operation S)
    (xs : Assignment (ProbeValue tests B P) op.arity.inputs) (y : ProbeValue tests B P op.arity.output) :
    evaluates tests B P (Term.primitive op) xs y ↔ operationGraph tests B P op xs y := by
  constructor
  · rintro ⟨ys, h, hg⟩
    have he : xs = ys := Assignment.ext (fun i => h i)
    exact he.symm ▸ hg
  · intro hg
    exact ⟨xs, fun _ => rfl, hg⟩

/-- A strict binder must obtain its initializer even when the body ignores it. -/
theorem evaluates_let_iff (P : tests.Probe) (init : Term S Γ a) (body : Term S (a :: Γ) s)
    (e : Assignment (ProbeValue tests B P) Γ) (y : ProbeValue tests B P s) :
    evaluates tests B P (init.letBind body) e y ↔
      ∃ x, evaluates tests B P init e x ∧ evaluates tests B P body (.cons x e) y :=
  Iff.rfl

/-- Taking the new variable in the body returns exactly the initializer's value. -/
theorem evaluates_let_here_iff (P : tests.Probe) (init : Term S Γ s)
    (e : Assignment (ProbeValue tests B P) Γ) (y : ProbeValue tests B P s) :
    evaluates tests B P (init.letBind (.var .here)) e y ↔ evaluates tests B P init e y := by
  constructor
  · rintro ⟨x, hx, eq⟩
    change x = y at eq
    exact eq ▸ hx
  · intro h
    exact ⟨y, h, rfl⟩

/-- Failure of a strict initializer prevents a value even in a constant body. -/
theorem not_evaluates_let_of_undefined (P : tests.Probe) (init : Term S Γ a) (body : Term S (a :: Γ) s)
    (e : Assignment (ProbeValue tests B P) Γ) (h : ¬ ∃ x, evaluates tests B P init e x)
    (y : ProbeValue tests B P s) : ¬ evaluates tests B P (init.letBind body) e y := by
  rintro ⟨x, hx, _⟩
  exact h ⟨x, hx⟩

/-- Renaming reads precisely the indicated occurrences of the supplied probe assignment. -/
theorem evaluates_rename (P : tests.Probe) (t : Term S Γ s) :
    ∀ {Δ : List S.SortType} (ρ : Renaming Γ Δ) (e : Assignment (ProbeValue tests B P) Δ) (y),
      evaluates tests B P (t.rename ρ) e y ↔ evaluates tests B P t (e.pull ρ) y := by
  induction t with
  | var i => intros; rfl
  | app op args ih =>
    intro Δ ρ e y
    simp only [Term.rename, evaluates, ih]
  | letBind init body hi hb =>
    intro Δ ρ e y
    simp only [Term.rename, evaluates, hi, hb, Assignment.pull_lift_cons]

/-- Extending both assignments by the binder preserves the evaluation of a substitution. -/
private theorem lift_substitution (P : tests.Probe) (θ : Substitution S Γ Δ)
    (e : Assignment (ProbeValue tests B P) Δ) (xs : Assignment (ProbeValue tests B P) Γ)
    (h : ∀ {a} (i : Var Γ a), evaluates tests B P (θ i) e (xs i)) (x : ProbeValue tests B P s) :
    ∀ {a} (i : Var (s :: Γ) a), evaluates tests B P (θ.lift i) (.cons x e) ((Assignment.cons x xs) i) := by
  intro a i
  cases i with
  | here => rfl
  | there i =>
    change evaluates tests B P ((θ i).rename (fun j => .there j)) (.cons x e) (xs i)
    simpa only [evaluates_rename, Assignment.pull_cons_there, Assignment.pull_id] using h i

/-- The graph of a capture-free simultaneous substitution is the original graph
at its argument values, for the exact substitution domain of Theorem 1.8. -/
theorem evaluates_substitute (P : tests.Probe) (t : Term S Γ s) :
    ∀ {Δ : List S.SortType} (θ : Substitution S Γ Δ) (e : Assignment (ProbeValue tests B P) Δ)
      (xs : Assignment (ProbeValue tests B P) Γ) (y),
      (∀ {a} (i : Var Γ a), evaluates tests B P (θ i) e (xs i)) →
      (evaluates tests B P (t.substitute θ) e y ↔ evaluates tests B P t xs y) := by
  induction t with
  | var i =>
    intro Δ θ e xs y h
    change evaluates tests B P (θ i) e y ↔ xs i = y
    exact ⟨fun hy => evaluates_unique tests B P _ e (h i) hy, fun hy => hy ▸ h i⟩
  | app op args ih =>
    intro Δ θ e xs y h
    simp only [Term.substitute, evaluates, fun i z => ih i θ e xs z h]
  | letBind init body hi hb =>
    intro Δ θ e xs y h
    simp only [Term.substitute, evaluates, fun z => hi θ e xs z h]
    exact exists_congr fun x => and_congr_right fun _ =>
      hb θ.lift (.cons x e) (.cons x xs) y (lift_substitution tests B P θ e xs h x)

/-- An ambient arrow realizes this individual total term if its action on
every generalized tuple belongs to the independently computed syntax graph. -/
def Represents (t : Term S Γ s) (f : (r.input Γ).obj (r.carrier B) ⟶ r.view.obj (r.carrier B s)) : Prop :=
  ∀ (P : tests.Probe) (e : Assignment (ProbeValue tests B P) Γ),
    evaluates tests B P t e (tuple tests B P e ≫ f)

/-- Detection by actual tuples makes the representing ambient arrow unique. -/
theorem represents_unique (t : Term S Γ s) {f g}
    (hf : Represents tests B t f) (hg : Represents tests B t g) : f = g := by
  apply tests.tuplePoint_ext Γ (r.carrier B)
  intro P p
  let e : Assignment (ProbeValue tests B P) Γ := ⟨fun {s} i => p ⟨s,i⟩⟩
  exact evaluates_unique tests B P t e (hf P e) (hg P e)

/-- Both directions of the partial graph compare the actual written term
with a lift to the displayed domain and the given value on that very lift. -/
def RepresentsGuarded (t : Term S Γ s) (dom : MonoOver ((r.input Γ).obj (r.carrier B)))
    (f : (dom : r.Ambient) ⟶ r.view.obj (r.carrier B s)) : Prop :=
  ∀ (P : tests.Probe) (e : Assignment (ProbeValue tests B P) Γ) (y : ProbeValue tests B P s),
    evaluates tests B P t e y ↔
      ∃ k : tests.probe.obj P ⟶ (dom : r.Ambient), k ≫ dom.arrow = tuple tests B P e ∧ k ≫ f = y

/-- The primitive total arrow represents the original total-operation program. -/
theorem represents_total (op : S.Total) :
    Represents tests B (Term.primitive (.total op)) (r.total B op) :=
  fun P e => (evaluates_primitive_iff tests B P (.total op) e _).2 rfl

/-- The primitive quantity arrow represents the original marked-operation program. -/
theorem represents_quantity (q : S.Quantity) :
    Represents tests B (Term.primitive (.quantity q)) (r.quantity B q) :=
  fun P e => (evaluates_primitive_iff tests B P (.quantity q) e _).2 rfl

/-- The partial primitive represents the written graph with its original
domain and value, including the direction from a term value to a domain lift. -/
theorem representsGuarded_partial (p : S.Partial) :
    RepresentsGuarded tests B (Term.primitive (.partialOp p)) (r.domain B p) (r.partialValue B p) :=
  fun P e y => evaluates_primitive_iff tests B P (.partialOp p) e y

end SHIGURE.SemanticChanges.ProgramTerm
