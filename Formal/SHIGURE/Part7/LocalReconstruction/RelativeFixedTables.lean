import Formal.SHIGURE.Part7.LocalReconstruction.RelativeMovingTables
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedSolutions

/-! # Primitive tables for an additional fixed part (§22.3)

## Implementation notes

The fixed diagram can have its own moving category. Its two comparison
cells must both be read before imposing a value test. An evaluation
defined before this step need not distinguish different fixed marks.
The ordinary and fixed problems share the same syntax block.
-/

noncomputable section

universe b h v u w m k s t r e

namespace SHIGURE.Reconstruction.Relative.FixedProblem

open CategoryTheory ConstrainedChanges SolutionFamily Geometry

variable {U : Type b} [Category.{h} U] (R : Records.{b,h,v,u,w,m} U)

/-- The ambient family for the fixed part, both comparisons and a test
on the records carrying the chosen fixed identification. -/
def supplement :
    Rows (Σ K : Pseudofunctor (LocallyDiscrete U) Cat.{s,t},
      Σ f : FamilyComparison R.changes K,
      Σ g : FamilyComparison (terminalGroupoidFamily (B := U)) K,
        Evaluation.{b,h,v,max u s,w,m,k} (R.withFixed f g)) :=
  (CoefficientFields.tables U).next fun K =>
    (ComparisonFields.tables R.changes K).next fun f =>
      (ComparisonFields.tables (terminalGroupoidFamily (B := U)) K).next fun g =>
        ValueFields.tables (R.withFixed f g)

variable (p : (supplement.{b,h,v,u,w,m,k,s,t} R).Data)

/-- Coefficients on the fixed part, including their unit and composition. -/
def ambient : Pseudofunctor (LocallyDiscrete U) Cat.{s,t} :=
  (CoefficientFields.tables U).assemble p.1

/-- The two comparison blocks share the same coefficient data. -/
def first : (ComparisonFields.tables R.changes (ambient R p)).Data := p.2.1

/-- A separate table on the terminal leg stores the selected comparison. -/
def second : (ComparisonFields.tables (terminalGroupoidFamily (B := U)) (ambient R p)).Data :=
  p.2.2.1

/-- The actual restriction of each record, with its comparison cells. -/
def restrict : FamilyComparison R.changes (ambient R p) :=
  (ComparisonFields.tables _ _).assemble (first R p)

/-- The fixed diagram can change in the prescribed way with the input. -/
def diagram : FamilyComparison (terminalGroupoidFamily (B := U)) (ambient R p) :=
  (ComparisonFields.tables _ _).assemble (second R p)

/-- Only now do we have the domain for the evaluation, including both marks. -/
def records := R.withFixed (restrict R p) (diagram R p)

/-- The last table records the value and membership on the enlarged records. -/
def values : (ValueFields.tables.{b,h,v,max u s,w,m,k} (records R p)).Data := p.2.2.2

/-- Evaluate using all the marked records, even when their values are disallowed. -/
def evaluation : Evaluation.{b,h,v,max u s,w,m,k} (records R p) :=
  (ValueFields.tables _).assemble (values R p)

/-- Both pairs of arrows entering the fixed square come from the supplied
tables at exactly this input arrow. -/
theorem comparison_entries {a b : U} (τ : a ⟶ b) (x : R.changes.obj ⟨a⟩) :
    let β := (restrict R p).naturality τ
    let δ := (diagram R p).naturality τ
    let i : Discrete PUnit.{1} := ⟨PUnit.unit⟩
    (((first R p).2.val a b τ).entries.value x).val = (β.hom.app x, β.inv.app x) ∧
      (((second R p).2.val a b τ).entries.value i).val = (δ.hom.app i, δ.inv.app i) :=
  ⟨rfl, rfl⟩

/-- The original value column remains the one used after fixing. -/
theorem action_entry {a b : U} (τ : a ⟶ b) (x : (values R p).1.value a) (y : (values R p).1.value b) :
    (Presentation.valueGraph (evaluation R p) τ).graph () x y ↔
      ((values R p).2.val.1 a b τ).graph () x y :=
  ValueFields.value_entry (records R p) (values R p) τ x y

variable {S : RuleShape.{r}} (H : U → RuleData.{r,u} S)
  [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]

/-- Coefficients and endpoints of the rules precede the extra fixed part.
No evaluation on the unmarked problem is a prerequisite. -/
def responses {Q : ∀ a, AdmissibleData (H a)} (T : RuleRecordTransport Q) :=
  (CoefficientFields.tables.{b,h,w,m} U).next fun M =>
    (ComparisonFields.tables (semanticRuleFamily T) M).next fun B =>
      (ComparisonFields.tables (terminalGroupoidFamily (B := U)) M).next fun point =>
        supplement.{b,h,v,u,w,m,k,s,t} (fromCoefficientRule T B point)

/-- The complete primitive tables with a common transport of the syntax
and the records. Both directions of the equivalence use the full rows. -/
def moving :=
  (Problem.predicates H).next fun Q => (TransportFields.rows Q).next fun T =>
    (SyntaxTransport.withPresentations.{b,h,r,u,v,e} T).pair
      (responses.{b,h,v,u,w,m,k,s,t,r} H T)

end SHIGURE.Reconstruction.Relative.FixedProblem
