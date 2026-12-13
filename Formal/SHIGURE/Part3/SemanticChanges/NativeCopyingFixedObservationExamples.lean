import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedObservation
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedObservationExamples

/-! # The existing two-observation fixture in the native Copying realization -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.ObservationExamples

open AlgebraicGeometry CategoryTheory Opposite CopyingTheory

/-- Use the integral affine base for the constant Copying realization of the two observations in
Construction 7.5. -/
private abbrev base := Spec (CommRingCat.of ℤ)

/-- Take the identity object over the integral base to test the Construction 7.5 equation on global
sections. -/
private abbrev test := Over.mk (𝟙 base)

/-- Realize the target of the two-observation example by the constant Copying functor over the
integers for Construction 7.5. -/
private def copiedTargetModel : Models theory.theory base :=
  (Copying.constantCopyingModelFunctor theory.theory ℤ).obj target.model

/-- Restrict that target to its named values so both endpoints use the same fixed sheaf in
Construction 7.5. -/
private def copyingData : SheafStructure values (Scheme.zariskiTopology.over base) :=
  Copying.restrictDeclarations theory.names.val copiedTargetModel.obj

/-- The independently specified Bool target realized as actual Copying sheaves. -/
def copiedTarget : FixedCopyingModel theory.names copyingData :=
  ⟨copiedTargetModel, rfl⟩

/-- Use the name map selecting true to test translation of the other observation in Construction
7.5. -/
private def selectTrue : Interpretation theory.theory theory.theory :=
  (selectNames true).toInterpretation (T := theory.theory)

/-- Use the fixed theory morphism of the true selection to pull back the target with its prescribed
values in Setting 7.1. -/
private theorem fixedTriangle :
    PreservesSharedTheoryTriangle (Theory.ofInterpretation selectTrue) theory.names theory.names :=
  ClosedFixedTheory.Hom.triangle (select true)

/-- The selection sends the false observation to the true one, supplying the compatibility needed
for Construction 7.5 evaluation. -/
private theorem designatedTriangle :
    (observation false).CopyingCompatible (observation true) selectTrue :=
  compatible_select false true

/-- The chosen designation satisfies Setting 7.1's semantic evaluation in Copying. -/
theorem copied_designated_evaluation :
    (observation false).CopyingEvaluationCompatible (observation true) selectTrue copyingData
      (DesignatedObservation.copyingState_eq designatedTriangle) :=
  DesignatedObservation.copyingEvaluation_of_compatible designatedTriangle copyingData

/-- The original source obtained by the native Copying pullback of that target. -/
def copiedSource : FixedCopyingModel theory.names copyingData :=
  fixedQuotientEndpoint fixedTriangle copiedTarget

/-- The fixed identity on the actual pullback supplies the original raw H. -/
def copyingPrimitive :
    FixedPrimitiveModelMap selectTrue theory.names copyingData copiedSource copiedTarget.model
      (fixedQuotientEndpoint fixedTriangle copiedTarget).fixed :=
  (fixedPrimitiveHomEquiv selectTrue theory.names copyingData copiedSource copiedTarget.model
    (fixedQuotientEndpoint fixedTriangle copiedTarget).fixed).symm (𝟙 copiedSource)

/-- Use the constant false section on the identity test to compare the designated readings of
Construction 7.5. -/
private def copyingState :
    (copiedSource.model.obj.carrier ((observation false).names.onSort ObservationSort.state)).val.obj
      (op test) :=
  Copying.nativeState base test false

/-- Each of the two original designated symbols reads its own literal value
in the copied target, on every section over the affine base. -/
theorem copiedTarget_observation (b : Bool)
    (x : (copiedTarget.model.obj.carrier ((observation b).names.onSort ObservationSort.state)).val.obj
      (op test)) :
    (observation b).readCopying copiedTarget (op test) x = Copying.nativeState base test b := by
  apply LocallyConstant.ext
  intro z
  exact ((Copying.restrictNativeMap (observation b).names
    (Copying.evaluateConstantSections targetStructure test z)).total_comm PUnit.unit
      (Assignment.cons x Assignment.empty))

/-- The actual raw Copying map with the correct designation reads the true
section of the original shared observation sheaf. -/
theorem copiedSource_observation :
    (observation false).readCopying copiedSource (op test) copyingState =
      Copying.nativeState base test true := by
  have equation := DesignatedObservation.readCopying_fixedPrimitive_of_evaluation
    (A := copiedSource) (B := copiedTarget)
    copied_designated_evaluation copyingPrimitive (op test) copyingState
  rw [copiedTarget_observation] at equation
  exact equation.symm

/-- The very same fixed native H rejects the semantic evaluation with the
other target designation, despite the aligned state sorts. -/
theorem copied_wrongDesignation_not_evaluation :
    ¬ (observation false).CopyingEvaluationCompatible (observation false) selectTrue copyingData rfl := by
  letI : Nonempty base := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  intro wrong
  have equation := DesignatedObservation.readCopying_fixedPrimitive_of_evaluation
    (A := copiedSource) (B := copiedTarget)
    wrong copyingPrimitive (op test) copyingState
  rw [copiedTarget_observation, copiedSource_observation] at equation
  have impossible := congrArg (fun a : LocallyConstant base Bool => a (Classical.choice inferInstance))
    equation
  exact Bool.false_ne_true impossible

/-- The wrong designation therefore fails the sufficient quotient-triangle test. -/
theorem copied_wrongDesignation_not_compatible :
    ¬ (observation false).CopyingCompatible (observation false) selectTrue := by
  intro wrong
  exact copied_wrongDesignation_not_evaluation
    (DesignatedObservation.copyingEvaluation_of_compatible wrong copyingData)

end SHIGURE.SemanticChanges.NativeSetFixedTheory.ObservationExamples
