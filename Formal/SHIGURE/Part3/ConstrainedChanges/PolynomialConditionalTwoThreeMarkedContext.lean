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

/-- Start with all declarations of the quadratic presentation to test proper context restriction in
Corollary 8.9. -/
private abbrev fullContext := DeclarationContext.full presentation

/-- Use the selected names of the full context to interpret the declarations of Construction 7.5 in
the original theory. -/
private abbrev fullNames := Selected.names fullContext

/-- Take the full selected signature without Laws to transport the underlying structure before
checking the Laws of Construction 7.5. -/
private abbrev fullEmptyTheory := (Selected.signature fullContext).emptyTheory

/-- Use the full selection's empty relation type to form the polynomial models in the Construction
7.5 example. -/
local instance fullEmptyRel : IsEmpty fullEmptyTheory.signature.Rel :=
  inferInstanceAs (IsEmpty (Selected.signature fullContext).Rel)

/-- The full selection contains no partial operations, allowing the total model pullback used for
Construction 7.5. -/
local instance fullEmptyPartial : IsEmpty fullEmptyTheory.signature.Partial :=
  inferInstanceAs (IsEmpty (Selected.signature fullContext).Partial)

/-- Use models of the total signature with no relations to transport named maps before restoring the
Laws in Construction 7.5. -/
local instance fullEmptyModeCategory : Category (LocallyFreePolynomialModels base fullEmptyTheory) :=
  LocallyFreePolynomialModels.category (X := base) (T := fullEmptyTheory)

/-- Interpret the full selected signature by its original names to pull back polynomial models for
Construction 7.5. -/
private abbrev fullProgram := fullNames.toInterpretation (T := theory)

/-- Use models satisfying all selected Laws as the domain of the proper context restriction in
Corollary 8.9. -/
private abbrev fullMode := LocallyFreePolynomialModels base (Selected.theory fullContext)
/-- Retain the original quadratic model category as the source of change records for the Corollary
8.9 context test. -/
private abbrev originalMode := LocallyFreePolynomialModels base theory

/-- Use the selected theory's polynomial morphisms for transport of full endpoint identifications in
Corollary 8.9. -/
local instance fullModeCategory : Category fullMode :=
  LocallyFreePolynomialModels.category (X := base) (T := Selected.theory fullContext)

/-- Use morphisms of the original quadratic theory to form the change groupoid before context
restriction in Corollary 8.9. -/
local instance originalModeCategory : Category originalMode :=
  LocallyFreePolynomialModels.category (X := base) (T := theory)

/-- The proper context still contains the state sort, so the probe of Corollary 8.9 survives removal
of the observation. -/
private abbrev retainedState : Selected.SortName properContext :=
  ⟨SortName.state, sort_mem_properContext SortName.state⟩

/-- Lift the retained state name along the context inclusion to compare both carrier functors in
Corollary 8.9. -/
private abbrev fullState := (Selected.namesOfLE properContext_le_full).onSort retainedState

/-- Use the descended state module as the same fixed mark before and after restriction in Corollary
8.9. -/
private abbrev markModule : base.Modules := (A).str.carrier SortName.state

/-- Pull back along the full signature interpretation to obtain the structure on which the selected
Laws of Construction 7.5 are checked. -/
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

/-- Reuse commutation with named operations and quantities to map original morphisms into the full
context of Construction 7.5. -/
private noncomputable def fullDisplayHom {input target : originalMode} (h : input ⟶ target) :
    fullDisplayModel input ⟶ fullDisplayModel target :=
  let named := (LocallyFreePolynomialModels.interpretationPullbackFunctor fullProgram).map h
  { onSort := named.onSort
    total_comm := named.total_comm
    quantity_comm := named.quantity_comm }

/-- Assemble the full display functor using the original sort maps to preserve endpoint comparisons
under Construction 7.5. -/
private noncomputable def toFull : originalMode ⥤ fullMode where
  obj := fullDisplayModel
  map := fullDisplayHom
  map_id _ := LocallyFreePolynomialModels.Hom.ext (funext fun _ => rfl)
  map_comp _ _ := LocallyFreePolynomialModels.Hom.ext (funext fun _ => rfl)

/-- Display the source of each original change in the full context before applying the restriction
of Corollary 8.9. -/
private abbrev fullSource : ChangeGroupoid originalMode ⥤ fullMode :=
  twoThreeMarkedSourceReadout ⋙ toFull

local notation "originalCarrier" =>
  LocallyFreePolynomialModels.carrier (X := base) (T := theory) SortName.state
local notation "fullCarrier" =>
  LocallyFreePolynomialModels.carrier (X := base) (T := Selected.theory fullContext) fullState

/-- Fix the original change's state carrier to the descended module before attaching the endpoint of
Construction 8.8. -/
private abbrev originalSourceMark :=
  EndpointFiber (twoThreeMarkedSourceReadout ⋙ originalCarrier) markModule

/-- Impose the same module mark at the selected full state name for the displayed fiber of
Construction 8.8. -/
private abbrev fullSourceMark := EndpointFiber (fullSource ⋙ fullCarrier) markModule

/-- The displayed state carrier agrees with the original, so transport the mark by identity in the
Corollary 8.9 context test. -/
private abbrev displaySourceMark : originalSourceMark ⥤ fullSourceMark :=
  endpointFiberMap (F := twoThreeMarkedSourceReadout ⋙ originalCarrier) (F' := fullSource ⋙ fullCarrier)
    (𝟭 (ChangeGroupoid originalMode)) (𝟭 base.Modules) (Iso.refl _) markModule markModule (Iso.refl _)

/-- Fix the marked source to the prescribed quadratic model to form the initial endpoint fiber of
Construction 8.8. -/
private abbrev originalEndpoint :=
  EndpointFiber (markedSourceEndpoint twoThreeMarkedSourceReadout SortName.state markModule) B

/-- Use the displayed fixed model and lifted state name to express the Construction 8.8 endpoint in
the full context. -/
private abbrev fullEndpoint :=
  EndpointFiber (markedSourceEndpoint fullSource fullState markModule) (toFull.obj B)

/-- Transport both the source mark and the endpoint identification through the full display for the
Corollary 8.9 restriction test. -/
private abbrev displayEndpoint : originalEndpoint ⥤ fullEndpoint :=
  endpointFiberMap displaySourceMark toFull (Iso.refl _) B (toFull.obj B) (Iso.refl _)

/-- Keep the probe's integer coefficients in the same base section ring throughout context
restriction in Corollary 8.9. -/
private abbrev probeCoefficients : ℤ →+* Γ(base, ⊤) := Int.castRingHom _

/-- Evaluate both directions of the displayed state identification with the original polynomial of
the Construction 8.8 example. -/
private abbrev fullEvaluation :=
  markedEndpointProbeEvaluation fullSource fullState markModule (toFull.obj B)
    (fun _ : Unit => twoThreeForwardGlobalProbe) (fun _ : Unit => twoThreeReverseGlobalProbe)
    probeCoefficients twoThreeEndpointProbePolynomial

/-- The state component and its mark are unchanged, so displaying the endpoint preserves the probe
value in Equation (8.1). -/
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

/-- Use equality of displayed and original evaluations to transport solutions with the same allowed
value in Equation (8.1). -/
private abbrev displaySolution :=
  evaluatedPullbackTransport twoThreeOriginalProbeEvaluation fullEvaluation twoThreeOriginalProbeLocus
    displayEndpoint displayEndpoint_value

/-- Restrict to the proper context retaining the state sort to test preservation of the original
solution in Corollary 8.9. -/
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
