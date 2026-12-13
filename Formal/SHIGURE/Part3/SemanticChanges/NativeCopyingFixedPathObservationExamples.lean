import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathObservationFixture

/-! # The same original fixed raw H with the correct and wrong observation names -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.ObservationFixture

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory
open NativeSetFixedTheory (DesignatedObservation ObservationSort)
open NativeSetFixedTheory.ObservationExamples (copiedTarget observation copiedTarget_observation)

/-- Use the restricted representative of the identity index to recover the original primitive map in
the Construction 7.5 test. -/
private abbrev rep := (ctx.property.representative (𝟙 point)).restrictedInterpretation

/-- The identity index preserves shared names, allowing the endpoint to be pulled back as fixed data
in Setting 7.1. -/
private theorem sharedId : SharedTheoryArrow chosen names (𝟙 point) :=
  SharedTheoryArrow.id chosen names point

/-- Source and target are the two actual endpoints of the original chosen pullback. -/
def pulled : FixedCopyingModel (names point) data :=
  fixedQuotientEndpoint sharedId endpoint

/-- The old observation fixture's native identity-on-pullback state
construction as an actual chosen fixed raw horizontal change. -/
def original : FixedRawChange chosen names (R := op base) data where
  source := point
  target := point
  theoryArrow := 𝟙 point
  shared := sharedId
  sourceModel := pulled
  targetModel := endpoint
  comparison :=
    (fixedPrimitiveHomEquiv rep (names point) data pulled endpoint.model pulled.fixed).symm (𝟙 pulled)

/-- Discreteness forces each index arrow to be an identity, so either selected observation is
compatible with itself in Construction 7.5. -/
private theorem choosesSame {a b : Index} (f : a ⟶ b) (read : Bool) :
    (selectedObservation read).CopyingCompatible (selectedObservation read)
      (ctx.property.representative f).restrictedInterpretation := by
  have equal : a = b := Discrete.ext (Discrete.eq_of_hom f)
  subst b
  have unit : f = 𝟙 a := Subsingleton.elim _ _
  change (selectedObservation read).names.ambientHom ≫
    Theory.ofInterpretation (ctx.property.representative f).restrictedInterpretation =
    (selectedObservation read).names.ambientHom
  rw [← chosen.restrictedTheoryFunctor_map ctx.val ctx.property f, unit,
    (chosen.restrictedTheoryFunctor ctx.val ctx.property).map_id a]
  change (selectedObservation read).names.ambientHom ≫ 𝟙 selectedTheory =
    (selectedObservation read).names.ambientHom
  exact CategoryTheory.Category.comp_id ((selectedObservation read).names.ambientHom)

/-- The true observation is a coherent designation over all allowed indices. -/
def coherent : FixedObservationFamily names () where
  observation _ := selectedObservation true
  compatible f _ := choosesSame f true

/-- The genuine sixth equation for the actual raw H in the selected context. -/
theorem original_observes :
    FixedObservationEquation (selectedObservation true) (selectedObservation true)
      pulled endpoint (DesignatedObservation.copyingState_eq (choosesSame (𝟙 point) true))
      original.totalHom.fiber :=
  original.observe coherent

/-- Use compatibility with the copied target to compute each named observation as its constant
Boolean section in Construction 7.5. -/
private theorem endpoint_read (b : Bool)
    (x : (endpoint.model.obj.carrier ((selectedObservation b).names.onSort ObservationSort.state)).val.obj
      (op test)) :
    (selectedObservation b).readCopying endpoint (op test) x = Copying.nativeState base test b := by
  have native := DesignatedObservation.copyingEvaluation_of_compatible (selected_designated b) data
    copiedTarget endpoint.fixed (op test) x
  rw [copiedTarget_observation] at native
  exact native.symm

/-- Choose the constant false section in the pulled model to test both observation names on a single
input in Construction 7.5. -/
private def initialState :
    (pulled.model.obj.carrier ((selectedObservation true).names.onSort ObservationSort.state)).val.obj
      (op test) :=
  Copying.nativeState base test false

/-- Apply the positive observation equation at the initial section to fix the source reading for the
negative Construction 7.5 test. -/
private theorem source_reads_true :
    (selectedObservation true).readCopying pulled (op test) initialState =
      Copying.nativeState base test true := by
  have positive := original_observes (op test) initialState
  rw [endpoint_read] at positive
  exact positive.symm

/-- The two observations use the same state sort, so the wrong output name still yields a typed
Construction 7.5 equation. -/
private theorem wrongState :
    rep.onSort ((selectedObservation true).names.onSort ObservationSort.state) =
      (selectedObservation false).names.onSort ObservationSort.state :=
  DesignatedObservation.copyingState_eq (choosesSame (𝟙 point) true)

/-- With the same H and the same fixed value sheaf, the other designated
target operation violates the sixth equation. -/
theorem original_rejects_wrong_designation :
    ¬ FixedObservationEquation (selectedObservation true) (selectedObservation false)
      pulled endpoint wrongState original.totalHom.fiber := by
  letI : Nonempty base := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  intro wrong
  have equation := wrong (op test) initialState
  rw [endpoint_read, source_reads_true] at equation
  exact Bool.false_ne_true
    (congrArg (fun value : LocallyConstant base Bool => value (Classical.choice inferInstance)) equation)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.ObservationFixture
