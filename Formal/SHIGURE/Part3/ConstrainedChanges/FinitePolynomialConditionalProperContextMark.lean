import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContext
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextModFourSign
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineExamplesFiniteLocus

/-! # A marked condition in the actual proper rich context modulo four

The original selected context drops the observation and retains the marked
parameter sort. Its actual identity and sign identifications are distinguished
by the original quadratic example's finite condition `X - 1 = 0` and unit `X`.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory MvPolynomial DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedProperContextExample ActualModelExamples
  FinitePolynomialConditionalAffine.FullOriginalExamples

/-- The unchanged rich specification at its original singleton index. -/
private abbrev markFamily := fun _ : Discrete PUnit.{1} => finiteSpec

/-- The original common-shape identification at every translation. -/
private abbrev markSame := fun _ : Discrete PUnit.{1} => (rfl : finiteSpec.shape = finiteSpec.shape)

/-- The original index functor and its original shared and fixed data. -/
private abbrev markIndex := constantOriginalDiagramIndex finiteSpec (Discrete PUnit.{1})

/-- The original translation labelled by the singleton index. -/
private abbrev markIndexPoint : Discrete PUnit.{1} := Discrete.mk PUnit.unit

/-- The original independent diagram modulo four, at its original index. -/
private def markDiagram : IndexedSemanticDiagram markFamily (R := ZMod 4) :=
  ⟨markIndexPoint, diagramModFour⟩

local notation "ctx" => indexedContextObject markFamily (fun _ => properU) (fun _ => pathTrees)
  (fun _ => proper_closed) (fun _ => fixedSorts) (fun _ => fixedTotals) (fun _ => fixedQuantities)
  (fun _ => extraSupport) (fun _ => unitSupport)
local notation "ctxForget" => indexedContextPointsForget markFamily finiteSpec.shape markSame
  (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts)
  (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport)
local notation "ctxIso" => indexedContextExternalEndpointIso markFamily finiteSpec.shape markSame
  markIndex (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts)
  (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport)
  properOriginalContextInput (𝟙 markIndexPoint) false

/-- The original rich theory at its source has no relation symbols. -/
local instance richMarkRelationEmpty : IsEmpty (finiteSpec.theory false).signature.Rel :=
  finiteSpec.relationEmpty false

/-- The original rich theory at its source has no partial symbols. -/
local instance richMarkPartialEmpty : IsEmpty (finiteSpec.theory false).signature.Partial :=
  finiteSpec.partialEmpty false

/-- Use the original row category in the total native sign readout. -/
local instance richMarkNaturalCategory : Category (NaturalModels (ZMod 4) (finiteSpec.theory false)) :=
  @NaturalModels.instCategory (ZMod 4) inferInstance (finiteSpec.theory false)
    (finiteSpec.relationEmpty false) (finiteSpec.partialEmpty false)

/-- Add the original identity quotient theory component to the actual native
sign isomorphism of the original modulo-four diagram source. -/
private def markedSignTotalData :
    TotalEndpointIso (polynomialTotalSemantics (ZMod 4))
      (diagramTotalModel diagramModFour false) (diagramTotalModel diagramModFour false) where
  theoryIso := Iso.refl _
  stateIso := naturalModelCategoryIso diagramModFourSign ≪≫
    (polynomialCoefficientFamily.theoryUnit (CommRingCat.of (ZMod 4))
      (diagramPolynomialTheory finiteSpec false)).app
        ⟨finiteSpec.rank false,diagramModFour.models false⟩

/-- The original selected parameter point lives at the actual fixed source. -/
def properModFourOriginalMark :
    PolynomialIndexedPoints.Points (ZMod 4) (diagramTotalModel diagramModFour false) :=
  ⟨SortName.parameter,fun _ => 1⟩

/-- The actual sign identification acts on the original parameter point by
minus one, before any declaration selection. -/
private theorem markedSignTotalData_point :
    PolynomialIndexedPoints.map (ZMod 4) markedSignTotalData.toIso.hom properModFourOriginalMark =
      (⟨SortName.parameter,fun j =>
        diagramModFourSign.hom.app (ZMod 4) SortName.parameter (fun _ => 1) j⟩ :
          PolynomialIndexedPoints.Points (ZMod 4) (diagramTotalModel diagramModFour false)) := by
  change (⟨SortName.parameter,_⟩ :
      PolynomialIndexedPoints.Points (ZMod 4) (diagramTotalModel diagramModFour false)) = _
  apply congrArg (fun w : Fin 1 → ZMod 4 => (⟨SortName.parameter,w⟩ :
    PolynomialIndexedPoints.Points (ZMod 4) (diagramTotalModel diagramModFour false)))
  simp only [markedSignTotalData, TotalEndpointIso.toIso_hom, TotalEndpointIso.toHom,
    Iso.trans_hom, polynomialCoefficientFamily_theoryUnit, Iso.app_hom, eqToIso.hom,
    eqToHom_app, cast_eq,
    PolynomialIndexedPoints.row_comp_apply (R := ZMod 4) (ZMod 4)
      (diagramPolynomialTheory finiteSpec false),
    PolynomialIndexedPoints.row_eqToHom_apply (R := ZMod 4) (ZMod 4)
      (diagramPolynomialTheory finiteSpec false),
    naturalModelCategoryIso, NaturalModels.homOfNative_val]
  exact funext fun _ => rfl

/-- The same original parameter vector inside the actual supported context. -/
private def contextMark :
    PolynomialIndexedPoints.Points (ZMod 4)
      (totalAtShape (properContextFamily markIndexPoint) finiteSpec.shape rfl (ctx markDiagram).2 false) :=
  ⟨⟨SortName.parameter,
    NaturalInterpretationContextExamples.sort_mem_properContext SortName.parameter⟩,fun _ => 1⟩

/-- Context point readout removes only the declaration-retention witness. -/
private theorem contextMark_original :
    ctxForget markDiagram (ZMod 4) false contextMark = properModFourOriginalMark := by
  dsimp only [contextMark, indexedContextPointsForget, Function.comp_apply]
  simp only [eqToHom_refl, PolynomialIndexedPoints.map_id, id_eq]
  rfl

/-- The original one-coordinate condition evaluates the parameter value of
the actual original labelled state point. -/
def properModFourParameterMark
    (p : PolynomialIndexedPoints.Points (ZMod 4) (diagramTotalModel diagramModFour false)) :
    Fin 1 → ZMod 4 :=
  fun _ => match p with
    | ⟨SortName.parameter,x⟩ => x (0 : Fin 1)
    | ⟨SortName.state,_⟩ | ⟨SortName.value,_⟩ => 0

/-- Act first by the actual external identification between the selected
diagram vertices, then read the retained original mark. -/
def properModFourMarkValue
    (α : diagramTotalModel diagramModFour false ≅ diagramTotalModel diagramModFour false)
    (base : α.hom.base = 𝟙 _) : Fin 1 → ZMod 4 :=
  properModFourParameterMark (ctxForget markDiagram (ZMod 4) false
    (PolynomialIndexedPoints.map (ZMod 4)
      (ctxIso diagramModFour diagramModFour α base).hom contextMark))

/-- The supported external identification keeps exactly the original mark. -/
theorem properModFourMarkValue_original
    (α : diagramTotalModel diagramModFour false ≅ diagramTotalModel diagramModFour false)
    (base : α.hom.base = 𝟙 _) :
    properModFourMarkValue α base =
      properModFourParameterMark (PolynomialIndexedPoints.map (ZMod 4) α.hom properModFourOriginalMark) :=
  congrArg properModFourParameterMark
    ((indexedContextExternalEndpointIso_points markFamily finiteSpec.shape markSame markIndex
      (fun _ => properU) (fun _ => pathTrees) (fun _ => proper_closed) (fun _ => fixedSorts)
      (fun _ => fixedTotals) (fun _ => fixedQuantities) (fun _ => extraSupport) (fun _ => unitSupport)
      properOriginalContextInput (𝟙 markIndexPoint) false diagramModFour diagramModFour α base
      (ZMod 4) contextMark).trans (congrArg (PolynomialIndexedPoints.map (ZMod 4) α.hom)
        contextMark_original))

/-- This accepted context actually omits the original observation declaration. -/
theorem properModFourMark_omits_observation :
    Declaration.total Total.observe ∉ (properU false).declarations :=
  fun h => observation_slot_not_kept h

/-- On the actual proper selected diagram, the identity is accepted and the
external sign is rejected by the same original equality and unit condition. -/
theorem properModFourMark_identity_and_sign :
    properModFourMarkValue (Iso.refl _) rfl ∈
        PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4) ∧
      properModFourMarkValue markedSignTotalData.toIso rfl ∉
        PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4) := by
  have positive : properModFourMarkValue (Iso.refl _) rfl = fun _ => (1 : ZMod 4) := by
    rw [properModFourMarkValue_original]
    change properModFourParameterMark (PolynomialIndexedPoints.map (ZMod 4) (𝟙 _) properModFourOriginalMark) = _
    rw [PolynomialIndexedPoints.map_id]
    rfl
  have negative : properModFourMarkValue markedSignTotalData.toIso rfl = fun _ => (-1 : ZMod 4) := by
    rw [properModFourMarkValue_original, markedSignTotalData_point]
    funext j
    change diagramModFourSign.hom.app (ZMod 4) SortName.parameter (fun _ => 1) (0 : Fin 1) = _
    exact diagramModFourSign_parameter (ZMod 4) (fun _ => 1) (0 : Fin 1)
  refine ⟨?_, ?_⟩
  · rw [positive]
    constructor
    · intro j
      simp only [parameterEquation, map_sub, MvPolynomial.aeval_X, map_one, sub_self]
    · intro j
      simpa only [parameterUnit, MvPolynomial.aeval_X] using (show IsUnit (1 : ZMod 4) from isUnit_one)
  · rw [negative]
    intro h
    have h₀ := h.1 (0 : Fin 1)
    have impossible : (-1 : ZMod 4) - 1 ≠ 0 := by decide
    exact impossible (by simpa only [parameterEquation, map_sub, MvPolynomial.aeval_X, map_one] using h₀)

/-- The original coefficient reduction is nonflat: four annihilates
a nonzero residue over the integers. -/
theorem properModFour_not_flat : ¬ Module.Flat ℤ (ZMod 4) := by
  intro flat
  letI : Module.Flat ℤ (ZMod 4) := flat
  have regular : IsRegular (4 : ℤ) := IsRegular.of_ne_zero (by decide)
  have injective := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 4) regular
  have same : (4 : ℤ) • (1 : ZMod 4) = (4 : ℤ) • (0 : ZMod 4) := by decide
  exact (by decide : (1 : ZMod 4) ≠ 0) (injective same)

/-- The canonical identity and the original sign are two external identifications
of the same original modulo-four source. -/
def properModFourIdentification (useSign : Bool) :
    diagramTotalModel diagramModFour false ≅ diagramTotalModel diagramModFour false :=
  if useSign then markedSignTotalData.toIso else Iso.refl _

/-- Both original identifications use the identity theory component. -/
theorem properModFourIdentification_base (useSign : Bool) :
    (properModFourIdentification useSign).hom.base = 𝟙 _ := by
  cases useSign <;> rfl

/-- The accepted and rejected marks use the same equality and unit condition. -/
theorem properModFourIdentification_mark :
    properModFourMarkValue (properModFourIdentification false) (properModFourIdentification_base false) ∈
        PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4) ∧
      properModFourMarkValue (properModFourIdentification true) (properModFourIdentification_base true) ∉
        PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4) :=
  properModFourMark_identity_and_sign

/-- Read the original parameter coordinate after forgetting only declaration retention
at the actual proper fixed source. -/
def properModFourContextMarkReadout
    (p : PolynomialIndexedPoints.Points (ZMod 4)
      (totalAtShape (properContextFamily markIndexPoint) finiteSpec.shape rfl (ctx markDiagram).2 false)) :
    Fin 1 → ZMod 4 :=
  properModFourParameterMark (ctxForget markDiagram (ZMod 4) false p)

/-- The original finite mark reads the selected vector in the actual retained model. -/
theorem properModFourMarkValue_readout
    (α : diagramTotalModel diagramModFour false ≅ diagramTotalModel diagramModFour false)
    (base : α.hom.base = 𝟙 _) :
    properModFourMarkValue α base =
      properModFourContextMarkReadout (PolynomialIndexedPoints.map (ZMod 4)
        (ctxIso diagramModFour diagramModFour α base).hom contextMark) := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
