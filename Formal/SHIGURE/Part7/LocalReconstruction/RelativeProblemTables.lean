import Formal.SHIGURE.Part7.LocalReconstruction.RelativePrimitiveFamilies
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleTransportFields
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeValueTables

/-! # Semantic inputs for the relative problem (Setting 22.4)

## Implementation notes

The type and rule declarations at each input and the ambient models
are fixed. First read the independent bits of admissibility at *all*
types, then the rule transport on raw outputs. The rule endpoint and
the realization of the input use separate comparison tables. Their
assembled values determine the type of possible identifications at
which to ask the evaluation. No chosen solution, representative or
section enters this order of queries.
-/

noncomputable section

universe b h v u w m k r

namespace SHIGURE.Reconstruction.Relative.Problem

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily Geometry

variable {U : Type b} [Category.{h} U] {S : RuleShape.{r}}
  (H : U → RuleData.{r,u} S) [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]
  (M : Pseudofunctor (LocallyDiscrete U) Cat.{w,m})

/-- All primitive predicates, including the ones at auxiliary types. -/
def predicates : Rows (∀ a : U, AdmissibleData (H a)) :=
  Rows.family fun a => Rows.family fun i => Rows.entries fun _ : (H a).Data i => Prop

/-- Semantic data at fixed rule and model signatures. The syntax transport and its
agreement with this action form a further block in the moving-rule problem. -/
abbrev Specification :=
  Σ Q : ∀ a, AdmissibleData (H a), Σ T : RuleRecordTransport Q,
    Σ B : FamilyComparison (semanticRuleFamily T) M,
    Σ point : FamilyComparison (terminalGroupoidFamily (B := U)) M,
      Evaluation.{b,h,v,u,w,m,k} (fromCoefficientRule T B point)

/-- An independent description in finite tables for each successive input.
The inverse of assembly returns every answer even outside the allowed domain. -/
def tables : Rows (Specification.{b,h,v,u,w,m,k,r} H M) :=
  (predicates H).next fun Q => (TransportFields.rows Q).next fun T =>
    (ComparisonFields.tables (semanticRuleFamily T) M).next fun B =>
      (ComparisonFields.tables (terminalGroupoidFamily (B := U)) M).next fun point =>
        ValueFields.tables (fromCoefficientRule T B point)

variable (t : (tables.{b,h,v,u,w,m,k,r} H M).Data)

/-- The independent admissibility bit at a specified input and primitive type. -/
theorem predicate_entry (a : U) (i : S.TypeName) (x : (H a).Data i) :
    x ∈ ((tables H M).assemble t).1 a i ↔ (t.1 a i).value x := Iff.rfl

/-- The arrow table links the assembled rule to the exact raw transport graph. -/
theorem transport_entry {a b : U} (τ : a ⟶ b) :
    ((tables H M).assemble t).2.1.map τ = (t.2.1.1 a b τ).assemble := rfl

/-- Restrict to the block of rule transports. -/
def action : RuleRecordTransport ((predicates H).assemble t.1) :=
  (TransportFields.rows _).assemble t.2.1

/-- The actual block of endpoint comparisons in a problem table. -/
def endpoint : (ComparisonFields.tables (semanticRuleFamily (action H M t)) M).Data :=
  t.2.2.1

/-- The separate realization block in the same problem table. -/
def realization : (ComparisonFields.tables (terminalGroupoidFamily (B := U)) M).Data :=
  t.2.2.2.1

/-- These three blocks determine the family before imposing the marked evaluation. -/
def records : Records.{b,h,v,u,w,m} U :=
  fromCoefficientRule (action H M t) ((ComparisonFields.tables _ M).assemble (endpoint H M t))
    ((ComparisonFields.tables _ M).assemble (realization H M t))

/-- The marked evaluation block in the original table. -/
def values : (ValueFields.tables.{b,h,v,u,w,m,k} (records H M t)).Data :=
  t.2.2.2.2

/-- Evaluation on the assembled problem, including the allowed subfunctor. -/
def evaluation : Evaluation.{b,h,v,u,w,m,k} (records H M t) :=
  (ValueFields.tables _).assemble (values H M t)

/-- Every identification uses the two specified directions of β at this record. -/
theorem endpoint_pair {a b : U} (τ : a ⟶ b) (c : (records H M t).changes.obj ⟨a⟩) :
    let β := (records H M t).endpoint.naturality τ
    (((endpoint H M t).2.val a b τ).entries.value c).val = (β.hom.app c, β.inv.app c) := rfl

/-- The input mark is read at the unique object of the terminal family. -/
theorem realization_pair {a b : U} (τ : a ⟶ b) :
    let α := (records H M t).mark τ
    (((realization H M t).2.val a b τ).entries.value ⟨PUnit.unit⟩).val = (α.hom, α.inv) := rfl

end SHIGURE.Reconstruction.Relative.Problem
