import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonNormalForms

/-! # Transport of generated record-comparison normal forms

Definition 8.5 transports every comparison label along the actual coefficient
or supported-declaration action. The primitive inputs below are a RuleMap,
a map of generating comparisons, and their original record meanings. The
identity/product/inverse relations are proved to transport using the derived
normal-form faithfulness, without requesting relation preservation as input.
-/

universe u v w

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

variable {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
  [Groupoid.{w} (R.Data S.outputType)] [Groupoid.{w} (R'.Data S.outputType)]
  (f : RuleMap R R')
  (g : RuleComparisonMap f (RuleComparisonGraph.recordArrows R)
    (RuleComparisonGraph.recordArrows R'))
  (F : R.Data S.outputType ⥤ R'.Data S.outputType)
  (objects : ∀ x, F.obj x = f.onData S.outputType x)
  (sound : GeneratorTransportSound g F objects)

include F objects sound

/-- The explicit id/product/inverse relations survive primitive transport.
The proof uses actual generator meanings and the already proved uniqueness
of the target single-generator normal form. -/
theorem recordComparisonPreservesRelations :
    PreservesRuleRelations (recordComparisonPresentation R)
      (recordComparisonPresentation R') g := by
  intro x y a b related
  apply (recordComparisonEvaluationFullyFaithful R').map_injective
  change (RuleComparisonGraph.recordArrows R').freeEvaluation.map (g.freeFunctor.map a) =
    (RuleComparisonGraph.recordArrows R').freeEvaluation.map (g.freeFunctor.map b)
  have ha := freeEvaluation_transport g F objects sound a
  have hb := freeEvaluation_transport g F objects sound b
  have equal := recordComparisonRelationsSound R x y a b related
  change (RuleComparisonGraph.recordArrows R).freeEvaluation.map a =
    (RuleComparisonGraph.recordArrows R).freeEvaluation.map b at equal
  rw [equal] at ha
  exact (cancel_epi _).mp (ha.symm.trans hb)

/-- Transport the actual quotient syntax through the existing primitive
RuleMap/quiver action and the derived preservation of generating relations. -/
def recordComparisonSyntaxTransport :
    SyntaxGroupoid (recordComparisonPresentation R) ⥤
      SyntaxGroupoid (recordComparisonPresentation R') :=
  syntaxTransport (recordComparisonPresentation R) (recordComparisonPresentation R') g
    (recordComparisonPreservesRelations f g F objects sound)

/-- A transported positive normal form is the positive normal form of the
transported original comparison, keeping its transported candidate endpoints. -/
theorem recordComparisonSyntaxTransport_generator
    (x y : FreeRuleGroupoid (RuleComparisonGraph.recordArrows R))
    (a : x.as.candidate.eval ⟶ y.as.candidate.eval) :
    (recordComparisonSyntaxTransport f g F objects sound).map
        ((CategoryTheory.Quotient.functor (RecordComparisonRelation R)).map
          (recordComparisonWord R x y a)) =
      (CategoryTheory.Quotient.functor (RecordComparisonRelation R')).map
        (recordComparisonWord R' (g.freeFunctor.obj x) (g.freeFunctor.obj y)
          (g.onGenerator a)) := by
  change (CategoryTheory.Quotient.functor (RecordComparisonRelation R')).map
      (g.freeFunctor.map (recordComparisonWord R x y a)) = _
  congr 1

end SHIGURE.ConstrainedChanges
