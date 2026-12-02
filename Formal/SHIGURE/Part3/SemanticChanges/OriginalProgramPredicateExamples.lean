import Formal.SHIGURE.Part3.SemanticChanges.ComparisonPredicateExamples
import Formal.SHIGURE.Part3.SemanticChanges.NativeCoherentTheoryMode
import Formal.SHIGURE.Part3.SemanticChanges.NativeStageComparisonEquations

/-!
# Native ledger witnesses for original program comparison

At the same split and atomic ledger endpoints the sum satisfies the original
stage equations and the zero state map violates the read equation. The fixed
scalar coordinate is shared by both assignments. Formation also distinguishes
the actual input correspondence from an absent one. The read arrow of the
separately given diagram is checked against the computed stage graph.
-/

open CategoryTheory

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalProgramPredicateExamples

open CanonicalPrimitive ComparisonPredicateExamples Ledger NativeCartesian

private abbrev ledgerInterpretation := nativeInterpretation ℚ
private abbrev ledgerTarget := atomicEndpoint.model
private abbrev ledgerSourceDiagram := primitiveAt (rule (nativeSplitTheory ℚ)) splitEndpoint.model

/-- For the same endpoints the original stage equations accept the sum and reject the zero map. -/
theorem ledger_stageEquations :
    let v := nativeStageData ledgerTarget ledgerInterpretation
    v.Equations ledgerSourceDiagram (fun s => ↾(ledgerValues sumSymbols s)) ∧
      ¬ v.Equations ledgerSourceDiagram (fun s => ↾(ledgerValues zeroSymbols s)) := by
  exact ⟨(nativeStageEquations_iff_setComparisonEquations _ _ _ _).mpr ledger_equations_detect_read.1,
    fun e => ledger_equations_detect_read.2
      ((nativeStageEquations_iff_setComparisonEquations _ _ _ _).mp e)⟩

private def fixedScalarSort (_ : Unit) : (nativeSplitTheory ℚ).signature.SortType := .scalar

private theorem fixedScalar_shared (j : Unit) : fixedScalarSort j ∈ Set.range ledgerShared.left.onSort :=
  ⟨.scalar, rfl⟩

private def fixedScalarValue (j : Unit) :
    splitEndpoint.model.obj.carrier (fixedScalarSort j) ⟶
      ledgerTarget.obj.carrier (ledgerInterpretation.onSort (fixedScalarSort j)) :=
  ↾(cast (nativeFixedCarrierEq ledgerShared ledgerInterpretation ledgerShared_compatible
    splitEndpoint atomicEndpoint (fixedScalarSort j) (fixedScalar_shared j)))

private theorem ledgerValues_fixed (H : LedgerSymbols) (j : Unit) :
    (↾(ledgerValues H (fixedScalarSort j))) = fixedScalarValue j := by
  ext x
  exact nativeStateMap_fixed ledgerShared ledgerInterpretation ledgerShared_compatible
    splitEndpoint atomicEndpoint H (fixedScalarSort j) (fixedScalar_shared j) x

/-- With the prescribed scalar coordinate, the six original equations accept and reject
those very same families of maps. -/
theorem ledger_stageSixEquations :
    let v := nativeStageData ledgerTarget ledgerInterpretation
    v.SixEquations ledgerSourceDiagram (fun s => ↾(ledgerValues sumSymbols s)) fixedScalarSort fixedScalarValue ∧
      ¬ v.SixEquations ledgerSourceDiagram (fun s => ↾(ledgerValues zeroSymbols s)) fixedScalarSort fixedScalarValue := by
  constructor
  · exact (nativeStageSixEquations_iff_setComparisonEquations _ _ _ _ _ _
      (ledgerValues_fixed sumSymbols)).mpr ledger_equations_detect_read.1
  · intro e
    exact ledger_equations_detect_read.2 ((nativeStageSixEquations_iff_setComparisonEquations _ _ _ _ _ _
      (ledgerValues_fixed zeroSymbols)).mp e)

private def absentContexts : SelectedOriginal.Contexts (r₀ := rule (nativeSplitTheory ℚ))
    ledgerInterpretation.onSort ledgerTarget rfl (originalAlgebra ledgerTarget) := fun _ => none

/-- The actual source assignments form all the translations. Removing their profile
correspondences leaves the named read unavailable. -/
theorem ledger_formed_at_actual_profiles :
    SelectedOriginal.Formed ledgerInterpretation
      (originalContexts _ _ ledgerInterpretation.onSort ledgerTarget) ∧
      ¬ SelectedOriginal.Formed ledgerInterpretation absentContexts := by
  refine ⟨originalFormed _ _, fun h => ?_⟩
  have bad : false = true := h.quantity .read
  cases bad

private def ledgerPullbackDiagram :=
  PrimitiveDiagram.reindex (rule (nativeSplitTheory ℚ)) (funext (carrierEq ledgerInterpretation ledgerTarget))
    (primitiveAt (rule (nativeSplitTheory ℚ)) ((pullback ledgerInterpretation).obj ledgerTarget))

private def shiftedReadDiagram :=
  { ledgerPullbackDiagram with quantity := fun q => ledgerPullbackDiagram.quantity q ≫ (↾fun x : ℚ => x + 1) }

/-- Changing only the displayed read arrow by adding one violates the original
stage computation at the identity input. -/
theorem ledger_computes_detects_shifted_read :
    let v := (originalFormed ledgerTarget ledgerInterpretation).stages
    v.Computes ledgerPullbackDiagram ∧ ¬ v.Computes shiftedReadDiagram := by
  let good := original_computes ledgerTarget ledgerInterpretation
  refine ⟨good, fun wrong => ?_⟩
  have eq : ledgerPullbackDiagram.quantity .read = shiftedReadDiagram.quantity .read :=
    ((originalFormed ledgerTarget ledgerInterpretation).stages.quantity .read).functional
      (good.quantity .read) (wrong.quantity .read)
  let xs : Assignment (ledgerTarget.obj.carrier ∘ ledgerInterpretation.onSort) [.state] :=
    .cons (0 : ℚ) .empty
  let result : ℚ := ledgerPullbackDiagram.quantity .read xs
  have value := congrArg (fun f => f xs) eq
  unfold shiftedReadDiagram at value
  change result = result + (1 : ℚ) at value
  exact (ne_of_lt (lt_add_of_pos_right result zero_lt_one)) value

private abbrev ledgerLeft := signatureRealization (nativeSplitTheory ℚ) ledgerShared.left
private abbrev ledgerRight := signatureRealization (nativeAtomicTheory ℚ) ledgerShared.right

/-- A pullback realizing this interpretation must form the read at the actual source input. -/
theorem ledger_realized_requires_contexts :
    ¬ Nonempty (RealizedInterpretationData (sh := ledgerShared) ledgerLeft ledgerRight
      (pullback ledgerInterpretation) ledgerInterpretation originalAlgebra (fun _ _ => none)) := by
  rintro ⟨data⟩
  exact ledger_formed_at_actual_profiles.2 (data.formed ledgerTarget)

/-- No realized symbol assignment has the zero ledger family as its completed map. -/
theorem ledger_symbols_reject_zero {M : (rule (signatureTheory ledgerShared.signature)).Category}
    (data : RealizedInterpretationData (sh := ledgerShared) ledgerLeft ledgerRight
      (pullback ledgerInterpretation) ledgerInterpretation originalAlgebra
      (originalContexts _ _ ledgerInterpretation.onSort))
    (left : ledgerLeft.reduct.obj splitEndpoint.model ≅ M)
    (right : ledgerRight.reduct.obj ledgerTarget ≅ M) :
    let A : ReferencedPrimitiveModel ledgerLeft.reduct M := ⟨splitEndpoint.model, left⟩
    let B : ReferencedPrimitiveModel ledgerRight.reduct M := ⟨ledgerTarget, right⟩
    ¬ ∃ H : data.Symbols A B,
      data.reference.components A B H.val = (fun s => ↾(ledgerValues zeroSymbols s)) := by
  dsimp only
  rintro ⟨H, zero⟩
  have actual := H.property.1
  change (originalFormed ledgerTarget ledgerInterpretation).stages.Equations ledgerSourceDiagram
    (data.reference.components ⟨splitEndpoint.model, left⟩ ⟨ledgerTarget, right⟩ H.val) at actual
  rw [original_stages_eq, zero] at actual
  exact ledger_stageEquations.2 actual

private def emptyReadStages :=
  { (originalFormed ledgerTarget ledgerInterpretation).stages with
    quantity := fun _ => {
      holds := fun _ _ => False
      restrict := fun h _ => False.elim h
      functional := fun h _ => False.elim h } }

/-- The actual primitive diagram presents its computations. A nowhere-defined read
cannot be presented as a quantity, because its identity input has no value. -/
theorem ledger_presentations_require_read :
    Nonempty (originalFormed ledgerTarget ledgerInterpretation).stages.Presentations ∧
      ¬ Nonempty emptyReadStages.Presentations := by
  let good := original_computes ledgerTarget ledgerInterpretation
  refine ⟨⟨{
    total := fun f => ⟨ledgerPullbackDiagram.total f, good.total f⟩
    quantity := fun q => ⟨ledgerPullbackDiagram.quantity q, good.quantity q⟩
    relation := fun r => nomatch r
    guard := fun p => nomatch p
    forward := fun p => nomatch p
    backward := fun p => nomatch p }⟩, ?_⟩
  rintro ⟨bad⟩
  obtain ⟨_, h⟩ := bad.quantity .read
  exact h

end SHIGURE.SemanticChanges.OriginalProgramPredicateExamples
