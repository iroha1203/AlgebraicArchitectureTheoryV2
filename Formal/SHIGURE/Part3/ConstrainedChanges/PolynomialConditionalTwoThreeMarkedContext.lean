import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedMarkedContextTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeMarkedCoefficient
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts

/-! # Retain the original state probe while dropping its observation declaration -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

open AlgebraicGeometry CategoryTheory DeclarationContext SemanticChanges
open SHIGURE.ConstrainedChanges ActualModelExamples SheafPolynomialQuadraticExamples
open NaturalInterpretationContextExamples

local notation "A" => polynomialDescendedModel actualEquations (fun _ => 1) quadraticBounds localCover localData
local notation "a" => Interpretation.identity theory
local notation "B" => LocallyFreePolynomialModels.interpretationPullback (Interpretation.identity theory)
  (LocallyFreePolynomialModels.ofBounded globalModel)

private abbrev fullContext := DeclarationContext.full presentation

private abbrev fullNames := Selected.names fullContext

private abbrev fullEmptyTheory := (Selected.signature fullContext).emptyTheory

local instance fullEmptyRel : IsEmpty fullEmptyTheory.signature.Rel :=
  inferInstanceAs (IsEmpty (Selected.signature fullContext).Rel)

local instance fullEmptyPartial : IsEmpty fullEmptyTheory.signature.Partial :=
  inferInstanceAs (IsEmpty (Selected.signature fullContext).Partial)

local instance fullEmptyModeCategory : Category (LocallyFreePolynomialModels base fullEmptyTheory) :=
  LocallyFreePolynomialModels.category (X := base) (T := fullEmptyTheory)

private abbrev fullProgram := fullNames.toInterpretation (T := theory)

private abbrev fullMode := LocallyFreePolynomialModels base (Selected.theory fullContext)
private abbrev originalMode := LocallyFreePolynomialModels base theory

local instance fullModeCategory : Category fullMode :=
  LocallyFreePolynomialModels.category (X := base) (T := Selected.theory fullContext)

local instance originalModeCategory : Category originalMode :=
  LocallyFreePolynomialModels.category (X := base) (T := theory)

private abbrev retainedState : Selected.SortName properContext :=
  ⟨SortName.state, sort_mem_properContext SortName.state⟩

private abbrev fullState := (Selected.namesOfLE properContext_le_full).onSort retainedState

private abbrev markModule : base.Modules := (A).str.carrier SortName.state

private abbrev emptyDisplay (input : originalMode) :=
  input.interpretationPullback fullProgram

/-- The displayed object uses the original named operations and proves the
original required Law in the selected signature on each actual test. -/
private noncomputable def fullDisplayModel (input : originalMode) : fullMode :=
  ⟨(emptyDisplay input).1, (emptyDisplay input).str, (emptyDisplay input).2.property.1,
    fun Y g name => by
      have namedStructure :
          ((emptyDisplay input).toModel Y g).obj = fullNames.restrict (input.toModel Y g).obj :=
        (congrArg (fun model : Model fullEmptyTheory => model.obj)
          (LocallyFreePolynomialModels.interpretationPullback_toModel fullProgram input Y g)).trans
          (fullNames.toInterpretation_pullback_obj_restrict (input.toModel Y g))
      change (Selected.selectLaw (P := presentation) (U := fullContext) (presentation.laws.statement name.val.val)
        (Declaration.lawBody_subset_of_mem name.val.property)).Holds ((emptyDisplay input).toModel Y g).obj
      rw [namedStructure]
      exact (PolynomialSupportedTerminals.selectedNames_law_iff (U := fullContext) (input.toModel Y g).obj
        (presentation.laws.statement name.val.val)
        (Declaration.lawBody_subset_of_mem name.val.property)).2 ((input.toModel Y g).property name.val.val)⟩

private noncomputable def fullDisplayHom {input target : originalMode} (h : input ⟶ target) :
    fullDisplayModel input ⟶ fullDisplayModel target :=
  let named := (LocallyFreePolynomialModels.interpretationPullbackFunctor fullProgram).map h
  { onSort := named.onSort
    total_comm := named.total_comm
    quantity_comm := named.quantity_comm }

private noncomputable def toFull : originalMode ⥤ fullMode where
  obj := fullDisplayModel
  map := fullDisplayHom
  map_id _ := LocallyFreePolynomialModels.Hom.ext (funext fun _ => rfl)
  map_comp _ _ := LocallyFreePolynomialModels.Hom.ext (funext fun _ => rfl)

private abbrev fullSource : ChangeGroupoid originalMode ⥤ fullMode :=
  twoThreeMarkedSourceReadout ⋙ toFull

local notation "originalCarrier" =>
  LocallyFreePolynomialModels.carrier (X := base) (T := theory) SortName.state
local notation "fullCarrier" =>
  LocallyFreePolynomialModels.carrier (X := base) (T := Selected.theory fullContext) fullState

private abbrev originalSourceMark :=
  EndpointFiber (twoThreeMarkedSourceReadout ⋙ originalCarrier) markModule

private abbrev fullSourceMark := EndpointFiber (fullSource ⋙ fullCarrier) markModule

private abbrev displaySourceMark : originalSourceMark ⥤ fullSourceMark :=
  endpointFiberMap (F := twoThreeMarkedSourceReadout ⋙ originalCarrier) (F' := fullSource ⋙ fullCarrier)
    (𝟭 (ChangeGroupoid originalMode)) (𝟭 base.Modules) (Iso.refl _) markModule markModule (Iso.refl _)

private abbrev originalEndpoint :=
  EndpointFiber (markedSourceEndpoint twoThreeMarkedSourceReadout SortName.state markModule) B

private abbrev fullEndpoint :=
  EndpointFiber (markedSourceEndpoint fullSource fullState markModule) (toFull.obj B)

private abbrev displayEndpoint : originalEndpoint ⥤ fullEndpoint :=
  endpointFiberMap displaySourceMark toFull (Iso.refl _) B (toFull.obj B) (Iso.refl _)

private abbrev probeCoefficients : ℤ →+* Γ(base, ⊤) := Int.castRingHom _

private abbrev fullEvaluation :=
  markedEndpointProbeEvaluation fullSource fullState markModule (toFull.obj B)
    (fun _ : Unit => twoThreeForwardGlobalProbe) (fun _ : Unit => twoThreeReverseGlobalProbe)
    probeCoefficients twoThreeEndpointProbePolynomial

private theorem displayEndpoint_value (x : originalEndpoint) :
    (fullEvaluation.obj (displayEndpoint.obj x)).as = (twoThreeOriginalProbeEvaluation.obj x).as := by
  have component : (fullCarrier).mapIso (toFull.mapIso x.iso) = (originalCarrier).mapIso x.iso :=
    Iso.ext rfl
  have originalMark : (𝟭 base.Modules).mapIso x.fst.iso = x.fst.iso := Iso.ext rfl
  have same :
      markedEndpointCarrierIso fullSource fullState markModule (toFull.obj B) (displayEndpoint.obj x) =
        markedEndpointCarrierIso twoThreeMarkedSourceReadout SortName.state markModule B x := by
    change ((Iso.refl _ ≪≫ (𝟭 base.Modules).mapIso x.fst.iso ≪≫ Iso.refl _).symm ≪≫
      (fullCarrier).mapIso (Iso.refl _ ≪≫ toFull.mapIso x.iso ≪≫ Iso.refl _)) =
        x.fst.iso.symm ≪≫ (originalCarrier).mapIso x.iso
    simp only [Iso.refl_trans, Iso.trans_refl, component, originalMark]
  exact congrArg (fun iso => endpointPolynomialProbeValue iso (fun _ : Unit => twoThreeForwardGlobalProbe)
    (fun _ : Unit => twoThreeReverseGlobalProbe) probeCoefficients twoThreeEndpointProbePolynomial) same

private abbrev displaySolution :=
  evaluatedPullbackTransport twoThreeOriginalProbeEvaluation fullEvaluation twoThreeOriginalProbeLocus
    displayEndpoint displayEndpoint_value

private abbrev restrictSolution :=
  retainMarkedConditionalFiber properContext_le_full fullSource (toFull.obj B) retainedState markModule
    (fun _ : Unit => twoThreeForwardGlobalProbe) (fun _ : Unit => twoThreeReverseGlobalProbe)
    probeCoefficients twoThreeEndpointProbePolynomial twoThreeOriginalProbeLocus

/-- The actual proper context drops observation while keeping the original
record, its state identification, and the same authored section value. -/
theorem twoThreeMarkedEndpoint_context :
    properContext ≠ fullContext ∧
      ∃ whole : SheafPolynomialEndpointIso a A globalModel,
      originalCoverEndpoint actualEquations (fun _ => 1) quadraticBounds localCover localData globalModel a whole =
        originalFixedEndpoint ∧
      ∃ x : EvaluatedFiber twoThreeOriginalProbeEvaluation twoThreeOriginalProbeLocus,
        x.fst = boundedMarkedEndpointObj twoThreeMarkedSourceReadout SortName.state
          twoThreeMarkedOriginalRecord twoThreeMarkedOriginalRecord_source whole ∧
          let y := (displaySolution ⋙ restrictSolution).obj x
          y.fst.fst.fst = twoThreeMarkedOriginalRecord ∧ y.snd.as.val = 1 + 1 ∧ y.snd.as.val ≠ 0 := by
  obtain ⟨whole, recovers, x, reads, _⟩ := twoThreeMarkedOriginalEndpoint_solution
  have computed : (twoThreeOriginalProbeEvaluation.obj x.fst).as = 1 + 1 := by
    rw [reads, boundedMarkedEndpointProbeValue]
    exact twoThreeGlobalProbe_of_original_recovery whole recovers
  refine ⟨properContext_ne_full, whole, recovers, x, reads, ?_, ?_⟩
  · exact congrArg (fun (endpoint : originalEndpoint) => endpoint.fst.fst) reads
  · have value := (Discrete.eq_of_hom x.iso.hom).symm.trans computed
    refine ⟨value, fun zero => ?_⟩
    have integer := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom (value.symm.trans zero)
    simp only [map_add, map_one, map_zero] at integer
    exact (by decide : ¬ ((1 : ℤ) + 1 = 0)) integer

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
