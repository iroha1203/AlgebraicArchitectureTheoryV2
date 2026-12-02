import Formal.SHIGURE.Part3.SemanticChanges.NativeGuardedProgramTerms
import Formal.SHIGURE.Part3.SemanticChanges.StageValueSemantics

/-!
# Native program graphs on generalized inputs

Construction 7.5 reads a written term on every family of Part I assignments.
Its graph at a stage consists of pointwise evaluations of that term. Positive
formulas likewise hold pointwise, so disjunction and existential witnesses
can vary over the stage. The chosen guard derivations identify the resulting
domain with the actual subtype used by the native interpretation.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

open ProgramTerm

variable {T : Theory.{u}} (B : Model T) {Γ : List T.signature.SortType}
variable {s r : T.signature.SortType} {Z : Type u}

/-- Evaluate the original term at each member of a family of assignments.
Part I uniqueness makes this a functional generalized graph. -/
def termStages (t : Term T.signature Γ s) :
    StageValue (Assignment B.obj.carrier Γ) (B.obj.carrier s) where
  holds x y := ∀ z, t.Evaluates B.obj (x z) (y z)
  restrict h k z := h (k z)
  functional h h' := ConcreteCategory.hom_ext (C := Type u) _ _ fun z =>
    t.evaluates_unique B.obj _ (h z) (h' z)

/-- Interpret the entire positive formula on the given family of inputs. -/
def predicateStages (p : Formula T.signature Γ) : Sieve (Assignment B.obj.carrier Γ) where
  arrows _ x := ∀ z, p.Holds B.obj (x z)
  downward_closed h k z := h (k z)

/-- The inclusion of the satisfaction subtype is the generic satisfying family. -/
noncomputable def predicatePresentation (p : Formula T.signature Γ) :
    StageValue.DomainPresentation (predicateStages B p) where
  mono := (evaluation T).predicate B p
  generic z := z.property
  factor x hx := ⟨↾fun z => ⟨x z, hx z⟩, rfl⟩

/-- The native stage graph satisfies the positive graph formula of Part I
at every parameter, including all bound witnesses. -/
theorem termStages_iff_holds_graph (t : Term T.signature Γ s)
    (x : Z ⟶ Assignment B.obj.carrier Γ) (y : Z ⟶ B.obj.carrier s) :
    (termStages B t).holds x y ↔ ∀ z, t.graph.Holds B.obj (.cons (y z) (x z)) := by
  change (∀ z, t.Evaluates B.obj (x z) (y z)) ↔ _
  simp only [Term.holds_graph_iff, Term.mem_eval_iff]

/-- Definedness of a generalized input is exactly pointwise satisfaction of
the written definedness formula. Its witnesses assemble to a value family. -/
theorem termStages_domain_iff (t : Term T.signature Γ s) (x : Z ⟶ Assignment B.obj.carrier Γ) :
    (termStages B t).domain x ↔ predicateStages B t.defined x := by
  constructor
  · rintro ⟨y, hy⟩ z
    exact ⟨y z, (termStages_iff_holds_graph B t x y).1 hy z⟩
  · intro h
    have point (z : Z) : ∃ v, t.graph.Holds B.obj (.cons v (x z)) := h z
    let y : Z ⟶ B.obj.carrier s := ↾fun z => Classical.choose (point z)
    exact ⟨y, (termStages_iff_holds_graph B t x y).2 fun z => Classical.choose_spec (point z)⟩

/-- Both directions of a guarded term's derivations identify its actual
domain with the specified positive predicate on each generalized input. -/
theorem guarded_domain_iff {p : Formula T.signature Γ} (t : GuardedTerm T p s)
    (x : Z ⟶ Assignment B.obj.carrier Γ) :
    (termStages B t.term).domain x ↔ predicateStages B p x := by
  rw [termStages_domain_iff]
  exact ⟨fun h z => t.inDomain.sound B.obj B.property (x z) (h z),
    fun h z => t.defined.sound B.obj B.property (x z) (h z)⟩

/-- The specified guard subtype presents the independently evaluated domain. -/
noncomputable def guardedPresentation {p : Formula T.signature Γ} (t : GuardedTerm T p s) :
    StageValue.DomainPresentation (termStages B t.term).domain where
  mono := (predicatePresentation B p).mono
  generic := (guarded_domain_iff B t _).2 (predicatePresentation B p).generic
  factor x hx := (predicatePresentation B p).factor x ((guarded_domain_iff B t x).1 hx)

/-- The value recovered on the generic guard is the native guarded evaluator. -/
theorem guardedPresentation_val {p : Formula T.signature Γ} (t : GuardedTerm T p s) :
    ((termStages B t.term).asPartial (guardedPresentation B t)).val =
      (evaluation T).guarded B (p := p) t := by
  apply AmbientPartial.val_eq_of_stageGraph_iff
  intro Z x y
  exact ((termStages B t.term).asPartial_graph_iff (guardedPresentation B t) x y).symm.trans
    (guarded_stageGraph_iff B t x y).symm

/-- A proof of total definedness supplies the identity input of the written
term, including when its syntax uses partial operations. -/
theorem termStages_total (t : (language T).Term Γ s) :
    (termStages B t.1).domain (𝟙 _) :=
  (termStages_domain_iff B t.1 _).2 fun x => t.2.sound B.obj B.property x True.intro

/-- The global arrow extracted from total definedness evaluates by the
original Part I evaluator on each assignment. -/
theorem termStages_totalValue (t : (language T).Term Γ s) :
    (termStages B t.1).totalValue (termStages_total B t) = (evaluation T).term B t := by
  have h := ((termStages B t.1).totalValue_graph_iff (termStages_total B t)
    (𝟙 _) ((evaluation T).term B t)).1
      (fun a => Interpretation.evaluates_definedValue B.obj t.1 a (t.2.sound B.obj B.property a True.intro))
  simpa only [Category.id_comp] using h

/-- The native graph of the written partial primitive is represented by its
original partial domain and its original value arrow on that very domain. -/
theorem namedPartial_stageGraph_iff (p : T.signature.Partial)
    (x : Z ⟶ Assignment B.obj.carrier (T.signature.partialArity p).inputs)
    (y : Z ⟶ B.obj.carrier (T.signature.partialArity p).output) :
    (termStages B (.primitive (.partialOp p))).holds x y ↔
      StageGraph ((rule T).domain B p) ((rule T).partialValue B p) x y := by
  constructor
  · intro h
    have edge (z : Z) := (B.obj.graph_partial_iff p (x z) (y z)).1
      ((Term.primitive_evaluates_iff B.obj (.partialOp p) (x z) (y z)).1 (h z))
    let k : Z ⟶ ↥(B.obj.partialDomain p) := ↾fun z => ⟨x z, (edge z).choose⟩
    exact ⟨k, rfl, ConcreteCategory.hom_ext (C := Type u) _ _ fun z => (edge z).choose_spec⟩
  · rintro ⟨k, rfl, rfl⟩ z
    exact (Term.primitive_evaluates_iff B.obj (.partialOp p) _ _).2
      ((B.obj.graph_partial_iff p _ _).2 ⟨(k z).property, rfl⟩)

/-- Strict unary application computes through an actual family of intermediate
values. This includes nested partial operations with a proper domain at each step. -/
theorem applyUnary_stages_iff (body : Term T.signature [s] r) (arg : Term T.signature Γ s)
    (x : Z ⟶ Assignment B.obj.carrier Γ) (y : Z ⟶ B.obj.carrier r) :
    (termStages B (body.applyUnary arg)).holds x y ↔
      ∃ v : Z ⟶ B.obj.carrier s, (termStages B arg).holds x v ∧
        (termStages B body).holds (↾fun z => Assignment.cons (v z) Assignment.empty) y := by
  constructor
  · intro h
    have step (z : Z) := (Term.evaluates_applyUnary_exists_iff body arg B.obj (x z) (y z)).1 (h z)
    exact ⟨↾fun z => (step z).choose, fun z => (step z).choose_spec.1, fun z => (step z).choose_spec.2⟩
  · rintro ⟨v, hv, hy⟩ z
    exact (Term.evaluates_applyUnary_exists_iff body arg B.obj (x z) (y z)).2 ⟨v z, hv z, hy z⟩

end SHIGURE.SemanticChanges.NativeCartesian
