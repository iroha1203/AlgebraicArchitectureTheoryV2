import Formal.SHIGURE.Part3.SemanticChanges.GenuineProgramTerms
import Formal.SHIGURE.Part3.SemanticChanges.NativeTranslationPrograms
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Written term graphs on native Cartesian probes

For the native case of Construction 7.5, a single point detects every
Cartesian tuple. Evaluating a generalized assignment at that point identifies
the recursive probe computation with Part I evaluation and its value graph.
Both derivations of a guarded term are used to identify its exact domain.

## Implementation notes

The probe category has one object and its image is the singleton type. This
gives the same tests to actual predicate subobjects and to term graphs,
with one component per variable occurrence including under a binder.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

/-- The singleton probes see every actual Cartesian assignment, including
the unique empty tuple and independent positions of the same sort. -/
def programInputPoints (T : Theory.{u}) : StructureInputPoints (rule T) where
  Probe := Cat.of (Discrete PUnit.{1})
  probe := (Functor.const _).obj (PUnit.{u+1} : Type u)
  tuplePoint _ _ _ p := ↾fun z => ⟨fun {s} i => p ⟨s,i⟩ z⟩
  tuplePoint_map _ _ {A B} f p := rfl
  tuplePoint_restrict {P Q} g Γ A p := rfl
  tuplePoint_ext Γ A {Y f g} h := by
    apply ConcreteCategory.hom_ext (C := Type u)
    intro e
    change Assignment A Γ at e
    exact ConcreteCategory.congr_hom (C := Type u)
      (h ⟨PUnit.unit⟩ (fun i => ↾fun _ => e i.2)) PUnit.unit

variable {T : Theory.{u}} (B : Model T)
variable {Γ : List T.signature.SortType} {s : T.signature.SortType}

/-- Evaluating an equality of singleton probes gives an equality in the native carrier. -/
private theorem point_apply {X : Type u} {f g : (PUnit.{u+1} : Type u) ⟶ X}
    (h : f = g) : f PUnit.unit = g PUnit.unit :=
  congrArg (fun k : (PUnit.{u+1} : Type u) ⟶ X => k PUnit.unit) h

/-- A map from the singleton is determined by its unique value. -/
private theorem point_ext {X : Type u} {f g : (PUnit.{u+1} : Type u) ⟶ X}
    (h : f PUnit.unit = g PUnit.unit) : f = g := by
  apply ConcreteCategory.hom_ext (C := Type u)
  intro x
  cases x
  exact h

/-- A native value as a generalized point from the singleton test object. -/
private def constPoint {X : Type u} (x : X) : (PUnit.{u+1} : Type u) ⟶ X := ↾fun _ => x

/-- Read each variable occurrence of a generalized assignment at its unique point. -/
def assignmentAtPoint {K : Type u} {X : K → Type u} {Δ : List K}
    (xs : Assignment (fun s => (PUnit.{u+1} : Type u) ⟶ X s) Δ) : Assignment X Δ :=
  ⟨fun i => xs i PUnit.unit⟩

/-- Make the singleton-parameter family of a native tuple. -/
private def constAssignment {K : Type u} {X : K → Type u} {Δ : List K}
    (x : Assignment X Δ) : Assignment (fun s => (PUnit.{u+1} : Type u) ⟶ X s) Δ :=
  ⟨fun i => constPoint (x i)⟩

/-- Adding a generalized binder before evaluating the tuple adds its actual native value. -/
private theorem atPoint_cons {K : Type u} {X : K → Type u} {Δ : List K} {a : K}
    (x : (PUnit.{u+1} : Type u) ⟶ X a)
    (xs : Assignment (fun s => (PUnit.{u+1} : Type u) ⟶ X s) Δ) :
    assignmentAtPoint (.cons x xs) = .cons (x PUnit.unit) (assignmentAtPoint xs) := by
  apply Assignment.ext
  intro t i
  cases i <;> rfl

/-- A native primitive's probe graph is the actual Part I primitive graph
at the singleton, including the membership proof of a partial operation. -/
theorem operationGraph_iff_native (P : (programInputPoints T).Probe) (op : Operation T.signature)
    (xs : Assignment (ProgramTerm.ProbeValue (programInputPoints T) B P) op.arity.inputs)
    (y : ProgramTerm.ProbeValue (programInputPoints T) B P op.arity.output) :
    ProgramTerm.operationGraph (programInputPoints T) B P op xs y ↔
      B.obj.Graph op (assignmentAtPoint xs) (y PUnit.unit) := by
  cases op with
  | total f =>
    rw [Structure.graph_total_iff]
    exact ⟨fun h => point_apply h, fun h => point_ext h⟩
  | quantity q =>
    rw [Structure.graph_quantity_iff]
    exact ⟨fun h => point_apply h, fun h => point_ext h⟩
  | partialOp p =>
    rw [Structure.graph_partial_iff]
    constructor
    · rintro ⟨k, h, v⟩
      have he : (k PUnit.unit).val = assignmentAtPoint xs :=
        point_apply h
      have hx : assignmentAtPoint xs ∈ B.obj.partialDomain p := he ▸ (k PUnit.unit).property
      refine ⟨hx, ?_⟩
      have same : (⟨assignmentAtPoint xs,hx⟩ : B.obj.partialDomain p) = k PUnit.unit := Subtype.ext he.symm
      exact (congrArg (B.obj.partialValue p) same).trans (point_apply v)
    · rintro ⟨hx, hv⟩
      let k := constPoint (⟨assignmentAtPoint xs,hx⟩ : B.obj.partialDomain p)
      exact ⟨k, point_ext rfl, point_ext hv⟩

/-- For every original syntax tree the recursive generalized graph is exactly
Part I evaluation on the same tuple and output. -/
theorem evaluates_iff_native (P : (programInputPoints T).Probe) (t : Term T.signature Γ s) :
    ∀ (e : Assignment (ProgramTerm.ProbeValue (programInputPoints T) B P) Γ)
      (y : ProgramTerm.ProbeValue (programInputPoints T) B P s),
      ProgramTerm.evaluates (programInputPoints T) B P t e y ↔
        t.Evaluates B.obj (assignmentAtPoint e) (y PUnit.unit) := by
  induction t with
  | var i =>
    intro e y
    exact ⟨fun h => point_apply h, fun h => point_ext h⟩
  | app op args ih =>
    intro e y
    constructor
    · rintro ⟨xs, hs, hg⟩
      exact ⟨assignmentAtPoint xs, fun i => (ih i e (xs i)).1 (hs i),
        (operationGraph_iff_native B P op xs y).1 hg⟩
    · rintro ⟨xs, hs, hg⟩
      exact ⟨constAssignment xs, fun i => (ih i e (constPoint (xs i))).2 (hs i),
        (operationGraph_iff_native B P op (constAssignment xs) y).2 hg⟩
  | letBind init body hi hb =>
    intro e y
    constructor
    · rintro ⟨x, hx, hv⟩
      refine ⟨x PUnit.unit, (hi e x).1 hx, ?_⟩
      simpa only [atPoint_cons] using (hb (.cons x e) y).1 hv
    · rintro ⟨x, hx, hv⟩
      refine ⟨constPoint x, (hi e (constPoint x)).2 hx, (hb (.cons (constPoint x) e) y).2 ?_⟩
      simpa only [atPoint_cons] using hv

/-- The output test of Construction 7.5 is precisely the original Part I
positive graph formula, including all witnesses of its ordered arguments. -/
theorem evaluates_iff_holds_graph (P : (programInputPoints T).Probe) (t : Term T.signature Γ s)
    (e : Assignment (ProgramTerm.ProbeValue (programInputPoints T) B P) Γ)
    (y : ProgramTerm.ProbeValue (programInputPoints T) B P s) :
    ProgramTerm.evaluates (programInputPoints T) B P t e y ↔
      t.graph.Holds B.obj (.cons (y PUnit.unit) (assignmentAtPoint e)) :=
  (evaluates_iff_native B P t e y).trans
    ((t.mem_eval_iff B.obj _ _).symm.trans (t.holds_graph_iff B.obj _ _).symm)

/-- The arrow produced by the native evaluator realizes its full written
total term. Its definedness follows from the original derivation in this model. -/
theorem represents_evaluation (term : (language T).Term Γ s) :
    ProgramTerm.Represents (programInputPoints T) B term.1 ((evaluation T).term B term) := by
  intro P e
  apply (evaluates_iff_native B P term.1 e _).2
  exact Interpretation.evaluates_definedValue B.obj term.1 (assignmentAtPoint e)
    (term.2.sound B.obj B.property (assignmentAtPoint e) True.intro)

/-- The native value on the translated guard realizes exactly the graph of
the written partial term. The two guard derivations give the two directions. -/
theorem representsGuarded_evaluation {p : Formula T.signature Γ} (term : GuardedTerm T p s) :
    ProgramTerm.RepresentsGuarded (programInputPoints T) B term.term
      ((evaluation T).predicate B p) ((evaluation T).guarded B (p := p) term) := by
  intro P e y
  rw [evaluates_iff_native]
  let xs := assignmentAtPoint e
  constructor
  · intro hy
    have hd : term.term.defined.Holds B.obj xs :=
      ⟨y PUnit.unit, (term.term.holds_graph_iff B.obj xs _).2 ((term.term.mem_eval_iff B.obj xs _).2 hy)⟩
    have hx := term.inDomain.sound B.obj B.property xs hd
    let k := constPoint (⟨xs,hx⟩ : {a : Assignment B.obj.carrier Γ // p.Holds B.obj a})
    refine ⟨k, point_ext rfl, point_ext ?_⟩
    exact Term.evaluates_unique B.obj term.term xs
      (Interpretation.evaluates_definedValue B.obj term.term xs (term.defined.sound B.obj B.property xs hx)) hy
  · rintro ⟨k, hk, hv⟩
    have he : (k PUnit.unit).val = xs := point_apply hk
    have edge := Interpretation.evaluates_definedValue B.obj term.term (k PUnit.unit).val
      (term.defined.sound B.obj B.property (k PUnit.unit).val (k PUnit.unit).property)
    have value := point_apply hv
    change Interpretation.definedValue B.obj term.term (k PUnit.unit).val
      (term.defined.sound B.obj B.property (k PUnit.unit).val (k PUnit.unit).property) = y PUnit.unit at value
    rw [value] at edge
    change term.term.Evaluates B.obj xs (y PUnit.unit)
    rw [← he]
    exact edge

end SHIGURE.SemanticChanges.NativeCartesian
