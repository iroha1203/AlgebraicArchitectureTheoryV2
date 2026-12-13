import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Quotient

/-! # Typed admissible rules and their evaluation

Definition 8.1 and Proposition 8.2.

## Implementation notes

The semantic predicates are supplied independently of the syntax. The
syntax has only rule applications, hence every leaf is a nullary rule.
Evaluation is a relation on raw syntax; a candidate is a closed expression
for which that relation has a value. Functionality removes any extra choice
of value. The free and quotient groupoids are the existing mathlib ones.
Transport keeps the rule shape fixed, as required by the same-symbol
transport of Definition 8.1.
-/

universe u v w e

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

/-- Definition 8.1(1–2): the types and finite input lists of rules;
arity zero is included. -/
@[ext]
structure RuleShape where
  TypeName : Type u
  outputType : TypeName
  Rule : Type u
  arity : Rule → ℕ
  inputType : (r : Rule) → Fin (arity r) → TypeName
  resultType : Rule → TypeName

/-- Definition 8.1(1–2): raw semantic data and partial rule interpretations.
No admissibility or generation-completeness condition is a field. -/
@[ext]
structure RuleData (S : RuleShape.{u}) where
  Data : S.TypeName → Type v
  Parameter : S.Rule → Type v
  domain : (r : S.Rule) → Set (Parameter r × ((i : Fin (S.arity r)) → Data (S.inputType r i)))
  interpret : (r : S.Rule) → domain r → Data (S.resultType r)

/-- Definition 8.1(4): finite closed typed rule expressions. -/
inductive RuleExpr {S : RuleShape.{u}} (R : RuleData.{u,v} S) : S.TypeName → Type (max u v)
  | app (r : S.Rule) (p : R.Parameter r)
      (arguments : (i : Fin (S.arity r)) → RuleExpr R (S.inputType r i)) :
      RuleExpr R (S.resultType r)

/-- Definition 8.1: bottom-up evaluation is defined only when every
child evaluates and the resulting tuple lies in the rule's domain. -/
inductive RuleEvaluates {S : RuleShape.{u}} {R : RuleData.{u,v} S} :
    {i : S.TypeName} → RuleExpr R i → R.Data i → Prop
  | app (r : S.Rule) (p : R.Parameter r)
      (arguments : (i : Fin (S.arity r)) → RuleExpr R (S.inputType r i))
      (values : (i : Fin (S.arity r)) → R.Data (S.inputType r i))
      (evaluated : ∀ i, RuleEvaluates (arguments i) (values i))
      (defined : (p, values) ∈ R.domain r) :
      RuleEvaluates (.app r p arguments) (R.interpret r ⟨(p, values), defined⟩)

/-- Inversion API for evaluation: retain the type together with each term,
so arbitrary, possibly noninjective rule-result types can be compared. -/
private theorem ruleEvaluates_app_inv {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    (r : S.Rule) (p : R.Parameter r)
    (args : (i : Fin (S.arity r)) → RuleExpr R (S.inputType r i))
    (x : R.Data (S.resultType r)) (h : RuleEvaluates (.app r p args) x) :
    ∃ (values : (i : Fin (S.arity r)) → R.Data (S.inputType r i))
      (defined : (p, values) ∈ R.domain r),
      (∀ i, RuleEvaluates (args i) (values i)) ∧
        x = R.interpret r ⟨(p, values), defined⟩ := by
  have inversion : ∀ {i : S.TypeName} {expression : RuleExpr R i} {value : R.Data i},
      RuleEvaluates expression value →
      ∃ (r' : S.Rule) (p' : R.Parameter r')
        (args' : (j : Fin (S.arity r')) → RuleExpr R (S.inputType r' j))
        (values : (j : Fin (S.arity r')) → R.Data (S.inputType r' j))
        (defined : (p', values) ∈ R.domain r'),
        (⟨i, expression⟩ : Sigma (RuleExpr R)) =
          ⟨S.resultType r', .app r' p' args'⟩ ∧
        (⟨i, value⟩ : Sigma R.Data) =
          ⟨S.resultType r', R.interpret r' ⟨(p', values), defined⟩⟩ ∧
        (∀ j, RuleEvaluates (args' j) (values j)) := by
    intro i expression value evaluated
    cases evaluated with
    | app r' p' args' values evaluated defined =>
        exact ⟨r', p', args', values, defined, rfl, rfl, evaluated⟩
  obtain ⟨r', p', args', values, defined, hexpression, hvalue, evaluated⟩ := inversion h
  let root : Sigma (RuleExpr R) → S.Rule := fun expression =>
    match expression with
    | ⟨_, .app rule _ _⟩ => rule
  have hr : r = r' := congrArg root hexpression
  subst r'
  have hexpr : RuleExpr.app r p args = RuleExpr.app r p' args' :=
    eq_of_heq (Sigma.mk.inj_iff.mp hexpression).2
  have hp' : p = p' := (RuleExpr.app.inj hexpr).1
  have hargs' : args = args' := (RuleExpr.app.inj hexpr).2
  subst p'
  subst args'
  exact ⟨values, defined, evaluated, eq_of_heq (Sigma.mk.inj_iff.mp hvalue).2⟩

/-- Evaluation API: a raw closed expression has at most one value. -/
theorem ruleEvaluates_unique {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    {i : S.TypeName} {e : RuleExpr R i} {x y : R.Data i}
    (hx : RuleEvaluates e x) (hy : RuleEvaluates e y) : x = y := by
  induction hx with
  | app r p arguments values evaluated defined ih =>
      obtain ⟨otherValues, otherDefined, otherEvaluated, hy⟩ :=
        ruleEvaluates_app_inv r p arguments y hy
      have hvalues : values = otherValues :=
        funext fun j => ih j (otherEvaluated j)
      subst otherValues
      exact hy.symm

/-- Definition 8.1: a candidate is a closed expression with defined evaluation. -/
abbrev RuleCandidate {S : RuleShape.{u}} (R : RuleData.{u,v} S) (i : S.TypeName) :=
  {e : RuleExpr R i // ∃ x, RuleEvaluates e x}

/-- The actual semantic value of a candidate; functionality proves that
the existential witness adds no choice to the mathematical object. -/
noncomputable def RuleCandidate.eval {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    {i : S.TypeName} (e : RuleCandidate R i) : R.Data i :=
  Classical.choose e.property

/-- Evaluation lemma for Definition 8.1. The witness that a closed expression is defined justifies
using its chosen value in the soundness induction of Proposition 8.2. -/
theorem RuleCandidate.evaluates {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    {i : S.TypeName} (e : RuleCandidate R i) : RuleEvaluates e.val e.eval :=
  Classical.choose_spec e.property

/-- Candidate evaluation is characterized by the original recursive
evaluation relation, so clients need not unfold the chosen value. -/
theorem RuleCandidate.eval_eq_iff {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    {i : S.TypeName} (e : RuleCandidate R i) (x : R.Data i) :
    e.eval = x ↔ RuleEvaluates e.val x := by
  constructor
  · intro h
    rw [← h]
    exact e.evaluates
  · intro h
    exact ruleEvaluates_unique e.evaluates h

/-- Constructor/destructor API for one rule application, including an
empty input tuple. The relation retains the actual application domain. -/
theorem ruleEvaluates_app_iff {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    (r : S.Rule) (p : R.Parameter r)
    (args : (i : Fin (S.arity r)) → RuleExpr R (S.inputType r i))
    (x : R.Data (S.resultType r)) :
    RuleEvaluates (.app r p args) x ↔
      ∃ (values : (i : Fin (S.arity r)) → R.Data (S.inputType r i))
        (defined : (p, values) ∈ R.domain r),
        (∀ i, RuleEvaluates (args i) (values i)) ∧
          x = R.interpret r ⟨(p, values), defined⟩ := by
  constructor
  · exact ruleEvaluates_app_inv r p args x
  · rintro ⟨values, defined, evaluated, rfl⟩
    exact RuleEvaluates.app r p args values evaluated defined

/-- Definition 8.1(1): independently specified semantic predicates on
every type, without any reference to candidate expressions. -/
abbrev AdmissibleData {S : RuleShape.{u}} (R : RuleData.{u,v} S) :=
  (i : S.TypeName) → Set (R.Data i)

/-- The local hypothesis of Proposition 8.2, including nullary rules. -/
def LocallySound {S : RuleShape.{u}} (R : RuleData.{u,v} S) (Q : AdmissibleData R) : Prop :=
  ∀ r (p : R.Parameter r) (x : (i : Fin (S.arity r)) → R.Data (S.inputType r i))
    (hd : (p, x) ∈ R.domain r),
    (∀ i, x i ∈ Q (S.inputType r i)) → R.interpret r ⟨(p, x), hd⟩ ∈ Q (S.resultType r)

/-- Proposition 8.2, object part: local rule soundness entails soundness
of every closed candidate by induction, including its nullary leaves. -/
theorem RuleCandidate.admissible {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    (Q : AdmissibleData R) (sound : LocallySound R Q)
    {i : S.TypeName} (e : RuleCandidate R i) : e.eval ∈ Q i := by
  have admissible_of_evaluates :
      ∀ {j : S.TypeName} {expression : RuleExpr R j} {value : R.Data j},
        RuleEvaluates expression value → value ∈ Q j := by
    intro j expression value evaluated
    induction evaluated with
    | app r p arguments values evaluated defined ih =>
        exact sound r p values defined ih
  exact admissible_of_evaluates e.evaluates

/-- The comparison-invariance hypothesis of Definition 8.1(3). -/
def ComparisonInvariant {S : RuleShape.{u}} (R : RuleData.{u,v} S)
    [Groupoid.{w} (R.Data S.outputType)] (Q : AdmissibleData R) : Prop :=
  ∀ {x y : R.Data S.outputType}, (x ⟶ y) → (x ∈ Q S.outputType ↔ y ∈ Q S.outputType)

/-- Definition 8.1(3): the independent full groupoid of admissible records. -/
abbrev AdmissibleGroupoid {S : RuleShape.{u}} (R : RuleData.{u,v} S)
    [Groupoid.{w} (R.Data S.outputType)] (Q : AdmissibleData R) :=
  (show ObjectProperty (R.Data S.outputType) from Q S.outputType).FullSubcategory

/-- Definition 8.1(4): comparison generators have their actual semantic
comparison specified independently of the relations imposed afterwards. -/
@[ext]
structure RuleComparisonGraph {S : RuleShape.{u}} (R : RuleData.{u,v} S)
    [Groupoid.{w} (R.Data S.outputType)] where
  Edge : RuleCandidate R S.outputType → RuleCandidate R S.outputType → Type e
  meaning : ∀ {e f}, Edge e f → (e.eval ⟶ f.eval)

/-- A presentation can take all original record comparisons as generators,
at their own Hom universe, even when the records inhabit a larger universe. -/
def RuleComparisonGraph.recordArrows {S : RuleShape.{u}} (R : RuleData.{u,v} S)
    [Groupoid.{w} (R.Data S.outputType)] : RuleComparisonGraph R where
  Edge x y := x.eval ⟶ y.eval
  meaning f := f

/-- Candidate vertices are a distinct type so their quiver is determined
by the chosen comparison graph. -/
@[ext]
structure RuleVertex {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] (G : RuleComparisonGraph R) where
  candidate : RuleCandidate R S.outputType

/-- Quiver for Definition 8.1. The specified generators between output candidates supply the edges
from which the free comparison groupoid is built. -/
instance ruleVertexQuiver {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] (G : RuleComparisonGraph R) : Quiver (RuleVertex G) :=
  ⟨fun e f => G.Edge e.candidate f.candidate⟩

/-- Definition 8.1: formal comparison words with inverses, using mathlib. -/
abbrev FreeRuleGroupoid {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] (G : RuleComparisonGraph R) :=
  Quiver.FreeGroupoid (RuleVertex G)

/-- The comparison-generator evaluation before quotienting. -/
@[simps!]
def RuleComparisonGraph.prefunctor {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] (G : RuleComparisonGraph R) :
    RuleVertex G ⥤q R.Data S.outputType where
  obj e := e.candidate.eval
  map f := G.meaning f

/-- Evaluation of free comparison words, including formal inverses. -/
def RuleComparisonGraph.freeEvaluation {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] (G : RuleComparisonGraph R) :
    FreeRuleGroupoid G ⥤ R.Data S.outputType :=
  Quiver.FreeGroupoid.lift G.prefunctor

/-- Definition 8.1(4): specified parallel comparison-word relations. -/
@[ext]
structure RulePresentation {S : RuleShape.{u}} (R : RuleData.{u,v} S)
    [Groupoid.{w} (R.Data S.outputType)] where
  graph : RuleComparisonGraph R
  relation : HomRel (FreeRuleGroupoid graph)

/-- Definition 8.1: the syntax groupoid is the quotient of the actual
free groupoid by the specified relations. -/
abbrev SyntaxGroupoid {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] (P : RulePresentation R) :=
  CategoryTheory.Quotient P.relation

/-- Proposition 8.2's hypothesis about the specified relations only. -/
def RelationsSound {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] (P : RulePresentation R) : Prop :=
  ∀ (x y : FreeRuleGroupoid P.graph) (f g : x ⟶ y),
    P.relation f g → P.graph.freeEvaluation.map f = P.graph.freeEvaluation.map g

/-- Proposition 8.2: the evaluation functor on the quotient syntax,
whose object admissibility is derived from local soundness. -/
def evaluationFunctor {S : RuleShape.{u}} {R : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] (P : RulePresentation R)
    (Q : AdmissibleData R) (sound : LocallySound R Q) (relations : RelationsSound P) :
    SyntaxGroupoid P ⥤ AdmissibleGroupoid R Q :=
  (show ObjectProperty (R.Data S.outputType) from Q S.outputType).lift
    (CategoryTheory.Quotient.lift P.relation P.graph.freeEvaluation relations)
    (by
      intro x
      exact RuleCandidate.admissible Q sound x.as.as.candidate)

/-- Definition 8.1 transport data on raw data and parameters. The
conditions mention only the primitive interpretation, never completeness. -/
@[ext]
structure RuleMap {S : RuleShape.{u}} (R R' : RuleData.{u,v} S) where
  onData : ∀ i, R.Data i → R'.Data i
  onParameter : ∀ r, R.Parameter r → R'.Parameter r
  domain_mem : ∀ r (x : R.domain r),
    (onParameter r x.val.1, fun i => onData _ (x.val.2 i)) ∈ R'.domain r
  interpret_comm : ∀ r (x : R.domain r),
    onData _ (R.interpret r x) =
      R'.interpret r ⟨(onParameter r x.val.1, fun i => onData _ (x.val.2 i)), domain_mem r x⟩

/-- Recursive action of a same-symbol transport on closed syntax. -/
def RuleMap.expression {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    (f : RuleMap R R') : {i : S.TypeName} → RuleExpr R i → RuleExpr R' i
  | _, .app r p args => .app r (f.onParameter r p) (fun i => f.expression (args i))

/-- Proposition 8.2 transport proof: evaluation commutes with primitive
transport by induction on the expression, rather than by assumption. -/
theorem RuleMap.evaluates {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    (f : RuleMap R R') {i : S.TypeName} {e : RuleExpr R i} {x : R.Data i}
    (hx : RuleEvaluates e x) : RuleEvaluates (f.expression e) (f.onData i x) := by
  induction hx with
  | app r p arguments values evaluated defined ih =>
      change RuleEvaluates
        (.app r (f.onParameter r p) (fun j => f.expression (arguments j)))
        (f.onData _ (R.interpret r ⟨(p, values), defined⟩))
      rw [f.interpret_comm r ⟨(p, values), defined⟩]
      exact RuleEvaluates.app r (f.onParameter r p)
        (fun j => f.expression (arguments j)) (fun j => f.onData _ (values j))
        ih (f.domain_mem r ⟨(p, values), defined⟩)

/-- Transport for Definition 8.1. Preservation of rule domains and interpretation sends the
evaluation witness to one for the transported expression. -/
def RuleMap.candidate {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    (f : RuleMap R R') {i : S.TypeName} (e : RuleCandidate R i) : RuleCandidate R' i :=
  ⟨f.expression e.val, ⟨f.onData i e.eval, f.evaluates e.evaluates⟩⟩

/-- Proposition 8.2, objectwise naturality for coefficient and declaration
transport. This includes nonflat coefficient maps. -/
theorem RuleMap.eval_candidate {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    (f : RuleMap R R') {i : S.TypeName} (e : RuleCandidate R i) :
    (f.candidate e).eval = f.onData i e.eval := by
  exact (RuleCandidate.eval_eq_iff (f.candidate e) (f.onData i e.eval)).2
    (f.evaluates e.evaluates)

end SHIGURE.ConstrainedChanges
