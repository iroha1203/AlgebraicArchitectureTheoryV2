import Formal.SHIGURE.Part7.LocalReconstruction.RelativeCoefficientTables
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeProblemTables
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSyntaxTransport

/-! # All tables for a problem with moving rules (Setting 22.4)

## Implementation notes

The semantic and syntactic blocks share the same input category,
admission predicates and record transport. The syntax block checks
the meanings of its words against this common record action. Its
presentation questions precede the questions on actions of generators.
The two graph systems overlap on the output type. Querying either of
them there gives exactly the same answer, including a negative answer.
-/

noncomputable section

universe b h v u w m k r e

namespace SHIGURE.Reconstruction.Relative.Problem

open CategoryTheory ConstrainedChanges Geometry SolutionFamily

variable {U : Type b} [Category.{h} U] {S : RuleShape.{r}}
  (H : U → RuleData.{r,u} S) [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]

/-- Realizations, marked values and coefficient actions for a fixed record
transport. The syntax and this block depend on exactly the same T. -/
def responses {Q : ∀ a, AdmissibleData (H a)} (T : RuleRecordTransport Q) :
    Rows (Σ M : Pseudofunctor (LocallyDiscrete U) Cat.{w,m},
      Σ B : FamilyComparison (semanticRuleFamily T) M,
      Σ point : FamilyComparison (terminalGroupoidFamily (B := U)) M,
        Evaluation.{b,h,v,u,w,m,k} (fromCoefficientRule T B point)) :=
  (CoefficientFields.tables U).next fun M =>
    (ComparisonFields.tables (semanticRuleFamily T) M).next fun B =>
      (ComparisonFields.tables (terminalGroupoidFamily (B := U)) M).next fun point =>
        ValueFields.tables (fromCoefficientRule T B point)

/-- The shared action is recovered first. Its two continuation blocks
read, respectively, the entire syntax and the entire marked evaluation. -/
def moving :=
  (predicates H).next fun Q => (TransportFields.rows Q).next fun T =>
    (SyntaxTransport.withPresentations.{b,h,r,u,v,e} T).pair
      (responses.{b,h,v,u,w,m,k,r} H T)

variable (p : (moving.{b,h,v,u,w,m,k,r,e} H).Data)

/-- The ambient category at each input, with all its coefficient comparisons. -/
def ambient : Pseudofunctor (LocallyDiscrete U) Cat.{w,m} :=
  (CoefficientFields.tables U).assemble p.2.2.2.1

/-- Separate the semantic input for the marked solution construction. -/
def semantic : (tables.{b,h,v,u,w,m,k,r} H (ambient H p)).Data :=
  ⟨p.1, p.2.1, p.2.2.2.2⟩

/-- Recover the generator sets, their meanings and every relation bit. -/
def symbols (a : U) : RulePresentation.{r,u,v,e} (H a) :=
  (SyntaxPresentations.rows (H a)).assemble (p.2.2.1.1 a)

/-- The transport block refers to exactly the action in the semantic tables. -/
def primitive :
    (SyntaxTransport.rows (symbols H p) (action H (ambient H p) (semantic H p))).Data :=
  p.2.2.1.2

/-- The output column of the primitive graph determines the output row of
the semantic functor on every record, before the admission test. -/
theorem output_entry {a b : U} (τ : a ⟶ b) (x : (H a).Data S.outputType)
    (y : (H b).Data S.outputType) :
    ((primitive H p).1.1 a b τ).val.1.graph S.outputType x y ↔
      ((semantic H p).2.1.1 a b τ).val.objects.value x = y :=
  SyntaxTransport.output_iff (symbols H p) (action H (ambient H p) (semantic H p))
    (primitive H p) τ x y

/-- The parameter column is independent of whether the rule contributes
to closed output terms. It recovers the actual primitive action. -/
theorem parameter_entry {a b : U} (τ : a ⟶ b) (r : S.Rule)
    (x : (H a).Parameter r) (y : (H b).Parameter r) :
    ((primitive H p).1.1 a b τ).val.2.graph r x y ↔
      ((SyntaxTransport.movement (symbols H p) (action H (ambient H p) (semantic H p))
        (primitive H p)).raw τ).onParameter r x = y :=
  SyntaxTransport.parameter_iff (symbols H p) (action H (ambient H p) (semantic H p))
    (primitive H p) τ r x y

end SHIGURE.Reconstruction.Relative.Problem
