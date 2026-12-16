import Formal.SHIGURE.Part4.Ariadne.RuleRecordRules

/-! # Syntax and evaluation of the action rules of Proposition 11.5a

## Implementation notes

Use every actual comparison as a generator in Definition 8.1. Comparing
the images of the origins gives a relation on parallel words that detects
all vertex maps by regularity. Comparing just the endpoints could instead
identify distinct automorphisms. The single nullary rule retains the
whole parameter, including its presentation label, so the two object
round trips hold by equality.
-/

noncomputable section
namespace SHIGURE.Ariadne.ActionRule
open CategoryTheory ConstrainedChanges
universe u v w t i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X}
  (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (W : Type s)

attribute [local instance] output

/-- Interpret a word of Definition 8.1 in the original comparison groupoid,
including the inverses provided by the regular action. -/
def wordComparison
    {x y : FreeRuleGroupoid (RuleComparisonGraph.recordArrows (rules H L S W))}
    (f : x ⟶ y) : Comparison x.as.candidate.eval y.as.candidate.eval :=
  (RuleComparisonGraph.recordArrows (rules H L S W)).freeEvaluation.map f

/-- The generators of Proposition 11.5a retain every equivariant comparison.
Relations test equality at the origin of each active sort. -/
def presentation : RulePresentation (rules H L S W) where
  graph := RuleComparisonGraph.recordArrows _
  relation := fun _ _ f g =>
    (wordComparison H L S W f).raw.offset = (wordComparison H L S W g).raw.offset

/-- Regularity upgrades the relation at the origins to equality on all inputs. -/
theorem relation_iff {x y : FreeRuleGroupoid (presentation H L S W).graph} (f g : x ⟶ y) :
    (presentation H L S W).relation f g ↔ ∀ v b,
      (wordComparison H L S W f).raw.app v b = (wordComparison H L S W g).raw.app v b := by
  change (wordComparison H L S W f).raw.offset = (wordComparison H L S W g).raw.offset ↔ _
  constructor
  · intro h v b
    rw [RegularMap.offset_injective h]
  · exact fun h => funext fun v => h v 0

/-- The relation hypothesis of Proposition 8.2 follows from component extensionality. -/
theorem relations : RelationsSound (presentation H L S W) := by
  intro x y f g h
  change wordComparison H L S W f = wordComparison H L S W g
  exact Comparison.ext ((relation_iff H L S W f g).mp h)

/-- Proposition 8.2 evaluates the quotient syntax in the independently
defined admissible groupoid of Proposition 11.5a. -/
def evaluate : SyntaxGroupoid (presentation H L S W) ⥤ Adm H L S W :=
  evaluationFunctor _ _ (sound H L S W) (relations H L S W)

/-- The raw expression of Definition 8.1 exists even for an unsuccessful record. -/
def expression (a : Record H L S W) : RuleExpr (rules H L S W) shape.outputType :=
  .app () a (fun i => Fin.elim0 i)

/-- Admissibility supplies precisely the application domain of the nullary rule. -/
theorem expression_evaluates (a : Adm H L S W) :
    RuleEvaluates (expression H L S W a.obj) a.obj :=
  .app (R := rules H L S W) () a.obj (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) a.property

/-- Generate a closed candidate from any independently admissible record. -/
def candidate (a : Adm H L S W) : RuleCandidate (rules H L S W) shape.outputType :=
  ⟨expression H L S W a.obj, a.obj, expression_evaluates H L S W a⟩

/-- Functionality of evaluation recovers the operations and the retained label. -/
theorem eval_candidate (a : Adm H L S W) : (candidate H L S W a).eval = a.obj :=
  (RuleCandidate.eval_eq_iff _ _).mpr (expression_evaluates H L S W a)

/-- The candidate is an object of the comparison-word quotient of Definition 8.1. -/
def toSyntax (a : Adm H L S W) : SyntaxGroupoid (presentation H L S W) :=
  ⟨⟨⟨candidate H L S W a⟩⟩⟩

/-- The evaluation functor recovers the original object of the full subgroupoid. -/
theorem evaluate_toSyntax (a : Adm H L S W) :
    (evaluate H L S W).obj (toSyntax H L S W a) = a :=
  ObjectProperty.FullSubcategory.ext (eval_candidate H L S W a)

/-- The only rule has no arguments, so its value determines the entire
expression. Retain its type index during inversion of the evaluation proof. -/
private theorem expression_of_evaluates {k : shape.TypeName} {e : RuleExpr (rules H L S W) k}
    {a : (rules H L S W).Data k} (h : RuleEvaluates e a) :
    HEq (expression H L S W a) e := by
  cases h with
  | app r p args values evaluated defined =>
    cases r
    have ha : args = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    subst args
    rfl

/-- Every syntax object is recovered from its evaluated record, with the
original expression rather than only an isomorphic candidate. -/
theorem toSyntax_evaluate (x : SyntaxGroupoid (presentation H L S W)) :
    toSyntax H L S W ((evaluate H L S W).obj x) = x := by
  have hc : candidate H L S W ((evaluate H L S W).obj x) = x.as.as.candidate :=
    Subtype.ext (eq_of_heq (expression_of_evaluates H L S W x.as.as.candidate.evaluates))
  exact congrArg (fun c => (⟨⟨⟨c⟩⟩⟩ : SyntaxGroupoid (presentation H L S W))) hc

end SHIGURE.Ariadne.ActionRule
