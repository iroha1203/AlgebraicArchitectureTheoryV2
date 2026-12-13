import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveChangeRepresentatives
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoExamples
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveRepresentativeTotalExamples

/-! # Independent representative identification and state distinction

A syntactically distinct unit-composite representative gives the same raw
quotient. Independently specified false and true changes are distinguished
even when their interpretation is identical and its theory arrow invertible.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.PrimitiveChangeQuotientBasicExamples

open CategoryTheory PrimitiveRepresentativeExamples SetTotalIsoExamples

/-- The original positive-conjunction input before changing its actual AST. -/
def originalClass := PrimitiveChangeQuotient.mk _ original

/-- The distinct unit-composite AST carries the original transported map. -/
def changedClass := PrimitiveChangeQuotient.mk _ changedRepresentative

/-- The original primitive ASTs are distinct independently of their quotient. -/
theorem original_ast_distinct :
    unitRepresentative.translation.operation (.total ()) ≠
      PrimitiveComparisonExamples.interpretation.translation.operation (.total ()) :=
  unitRepresentative_operation_ne

/-- Mutual derivability, with original raw transport, identifies the classes. -/
theorem original_class_eq : originalClass = changedClass :=
  PrimitiveChangeQuotient.mk_transport unitRepresentative_equivalent.symm original

/-- The representative-independent arrow retains every original carrier value. -/
theorem original_values (s x : Bool) :
    (TotalModel.state originalClass.toTotalHom).hom.onSort s x = x := rfl

/-- A constant-false input is supplied independently of any semantic inverse. -/
def falseClass := PrimitiveChangeQuotient.mk swapInterpretation
  (rawChange swapInterpretation (fun _ => false))

/-- The constant-true input has the same interpretation and independent values. -/
def trueClass := PrimitiveChangeQuotient.mk swapInterpretation
  (rawChange swapInterpretation (fun _ => true))

/-- Original false values survive quotient evaluation at every sort and element. -/
theorem false_values (s x : Bool) :
    (TotalModel.state falseClass.toTotalHom).hom.onSort s x = false := rfl

/-- Original true values likewise survive without any identification with false. -/
theorem true_values (s x : Bool) :
    (TotalModel.state trueClass.toTotalHom).hom.onSort s x = true := rfl

/-- The negative example fails already in the actual original total state. -/
theorem false_total_ne_true : falseClass.toTotalHom ≠ trueClass.toTotalHom := by
  intro same
  have states := Pseudofunctor.CoGrothendieck.Hom.congr same
  have point := congrArg (fun f => f.hom.onSort false false) states
  have impossible : false = true := by
    simpa only [Model.comp_apply (T := booleanTheory),
      Model.eqToHom_apply (T := booleanTheory), cast_eq] using point
  exact Bool.false_ne_true impossible

/-- The primitive quotient keeps the two independently chosen changes distinct. -/
theorem false_class_ne_true : falseClass ≠ trueClass := by
  intro same
  exact false_total_ne_true (congrArg PrimitiveChangeQuotient.toTotalHom same)

/-- No invertibility condition on the change was introduced by the quotient. -/
theorem false_not_isIso : ¬ IsIso falseClass.toTotalHom := collapse_not_isIso

end SHIGURE.SemanticChanges.PrimitiveChangeQuotientBasicExamples
