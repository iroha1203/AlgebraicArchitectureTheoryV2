import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedTables
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedRules

/-! # Reading all fields of the moving problem with fixed parts (§22.3)

## Implementation notes

Keep a single rule transport for the syntax and the fixed square.
Form the evaluation only after recovering that square, so a local
solution can depend on its full fixed identification.
-/

noncomputable section

universe b h v u w m k s t r e z l n i j c f

namespace SHIGURE.Reconstruction.Relative.FixedProblem

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily Geometry

variable {U : Type b} [Category.{h} U] {S : RuleShape.{r}}
  (H : U → RuleData.{r,u} S) [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]
  (p : (moving.{b,h,v,u,w,m,k,s,t,r,e} H).Data)

/-- Predicate answers on all primitive types. -/
def admission : ∀ a, AdmissibleData (H a) :=
  (Problem.predicates H).assemble p.1

/-- The semantic transport shared by expressions and the restriction map. -/
def action : RuleRecordTransport (admission H p) :=
  (TransportFields.rows _).assemble p.2.1

/-- Recover the names of generators and each comparison relation. -/
def symbols (a : U) : RulePresentation.{r,u,v,e} (H a) :=
  (SyntaxPresentations.rows (H a)).assemble (p.2.2.1.1 a)

/-- Typed action and words over the actual transport of records. -/
def primitive : (SyntaxTransport.rows (symbols H p) (action H p)).Data :=
  p.2.2.1.2

/-- Separate the semantic fields after the recovery of the common action. -/
def fields : (responses.{b,h,v,u,w,m,k,s,t,r} H (action H p)).Data :=
  p.2.2.2

/-- Coefficient categories and their comparisons for ordinary endpoints. -/
def models : Pseudofunctor (LocallyDiscrete U) Cat.{w,m} :=
  (CoefficientFields.tables U).assemble (fields H p).1

/-- The endpoint and its transport cells. -/
def endpoint : FamilyComparison (semanticRuleFamily (action H p)) (models H p) :=
  (ComparisonFields.tables _ _).assemble (fields H p).2.1

/-- The realization of the input including the action on all arrows. -/
def point : FamilyComparison (terminalGroupoidFamily (B := U)) (models H p) :=
  (ComparisonFields.tables _ _).assemble (fields H p).2.2.1

/-- Ordinary records before the further fixed part. -/
def base : Records.{b,h,v,u,w,m} U :=
  fromCoefficientRule (action H p) (endpoint H p) (point H p)

/-- Read the independent entries for restrictions, diagram, and evaluation. -/
def extra : (supplement.{b,h,v,u,w,m,k,s,t} (base H p)).Data := (fields H p).2.2.2

variable (d : ∀ a, RuleFields.{r,u,v,z} (H a))

/-- All syntax transport, including auxiliary types and parameter names. -/
def onRules {a b : U} (τ : a ⟶ b) :
    RuleMap ((d a).labels.view (admission H p a)).rules
      ((d b).labels.view (admission H p b)).rules :=
  TypeGraphs.localize (d a).labels (d b).labels (admission H p a) (admission H p b)
    ((SyntaxTransport.movement (symbols H p) (action H p) (primitive H p)).raw τ)

variable (M : ∀ a : U, Row.{m,w,n,l} ((models H p).obj ⟨a⟩))
  (N : ∀ a : U, Row.{t,s,c,f} ((ambient (base H p) (extra H p)).obj ⟨a⟩))

/-- The record comparison on the specified labels followed by the fixed square. -/
def presentation : Presentation (records (base H p) (extra H p)) :=
  (RuleFamily.fromFields (action H p) (endpoint H p) (point H p) d M).withFixed
    (restrict (base H p) (extra H p)) (diagram (base H p) (extra H p)) N

end SHIGURE.Reconstruction.Relative.FixedProblem
