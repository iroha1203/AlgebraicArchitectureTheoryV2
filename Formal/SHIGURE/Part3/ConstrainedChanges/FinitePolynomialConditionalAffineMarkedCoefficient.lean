import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineEndpointCoefficientNaturality
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineMarkedEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineMarkedScheme
import Mathlib.Data.ZMod.Basic

/-! # The original identity and sign endpoint points after reduction modulo three

The existing quadratic points are placed on their original identity theory
component. The marked forward entry satisfies the same finite locus after
coefficient change precisely for the identity-identified target.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples.MarkedEndpoint

open CategoryTheory CategoryTheory.Limits MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates GeneralQuadraticExamples PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals FinitePolynomialDiagramComparisonExamples
  ActualModelExamples FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAbsolute
  FinitePolynomialEndpointAffine FinitePolynomialEndpointEvaluation

/-- The original quadratic family indexed by its singleton translation. -/
private abbrev family := fun _ : Discrete PUnit.{1} => quadraticSpec
/-- The common original quadratic diagram shape. -/
private abbrev shape := quadraticSpec.shape
/-- Each translation has the same original diagram shape. -/
private abbrev same := fun _ : Discrete PUnit.{1} => (rfl : quadraticSpec.shape = shape)
/-- The original singleton diagram index and its shared data. -/
private abbrev index := constantOriginalDiagramIndex quadraticSpec (Discrete PUnit.{1})
/-- The translation used by both original marked records. -/
private abbrev chosen : Discrete PUnit.{1} := Discrete.mk PUnit.unit

/-- The theory of the original selected endpoint. -/
private abbrev fixedTheory := diagramPolynomialTheory quadraticSpec vertex
/-- The original theory identification shared by the two evaluations. -/
private abbrev theoryIdentification : fixedTheory ≅ fixed.of.base := Iso.refl _

/-- The quadratic endpoint theory has no relation symbols. -/
local instance markedCoefficientRelationEmpty : IsEmpty (quadraticSpec.theory vertex).signature.Rel :=
  quadraticSpec.relationEmpty vertex
/-- The quadratic endpoint theory has no partial symbols. -/
local instance markedCoefficientPartialEmpty : IsEmpty (quadraticSpec.theory vertex).signature.Partial :=
  quadraticSpec.partialEmpty vertex
/-- Use the original native category for evaluating the sign isomorphism. -/
local instance markedCoefficientNativeCategory : Category (NaturalModels ℤ (quadraticSpec.theory vertex)) :=
  @NaturalModels.instCategory ℤ inferInstance (quadraticSpec.theory vertex)
    (quadraticSpec.relationEmpty vertex) (quadraticSpec.partialEmpty vertex)


/-- The original marked fixed model, with its original rank. -/
private abbrev originalFixedModel : NaturalModels ℤ (quadraticSpec.theory vertex) :=
  ⟨endpointRank, endpointModel⟩

/-- The fixed model in the identity theory component of the whole chart. -/
private abbrev chartFixedModel : NaturalModels ℤ (quadraticSpec.theory vertex) :=
  theoryFixedModel quadraticSpec vertex fixed.of theoryIdentification

/-- The identity theory component uses the same original marked fixed model. -/
private theorem chartFixedModel_eq : originalFixedModel = chartFixedModel := by
  change originalFixedModel = (PolynomialTheory.modelPullback (R := ℤ) (𝟙 fixedTheory)).obj fixed.of.fiber
  rw [PolynomialTheory.modelPullback_id]
  rfl

/-- Reduction of the existing integer coefficients modulo three. -/
private def reduction : ℤ →ₐ[ℤ] ZMod 3 := Algebra.ofId ℤ (ZMod 3)

/-- The candidate coefficient point and relative chart point at a specified fixed model. -/
private abbrev At (M : NaturalModels ℤ (quadraticSpec.theory vertex))
    (S : Type) [CommRing S] [Algebra ℤ S] :=
  AbsolutePoint (R := ℤ) (S := S) quadraticSpec vertex M.1 M.2

/-- Use the same point after the proved equality of the fixed native models. -/
private def reindexAbsolute {M N : NaturalModels ℤ (quadraticSpec.theory vertex)}
    {S : Type} [CommRing S] [Algebra ℤ S] (h : M = N) (p : At M S) : At N S := h ▸ p

/-- Postcompose the original candidate point and map its original relative coordinates. -/
private def reduceAbsolute (M : NaturalModels ℤ (quadraticSpec.theory vertex)) (p : At M ℤ) :
    At M (ZMod 3) :=
  ⟨reduction.comp p.1, relativeCoefficientPoint quadraticSpec vertex M.1 M.2 reduction p.1 p.2⟩

/-- The fixed model equality only reindexes the same two coefficient point types. -/
private theorem reduceAbsolute_reindex
    {M N : NaturalModels ℤ (quadraticSpec.theory vertex)} (h : M = N) (p : At M ℤ) :
    reduceAbsolute N (reindexAbsolute h p) = reindexAbsolute h (reduceAbsolute M p) := by
  cases h
  rfl

/-- Recover a point of the actual whole chart from one of the existing
marked endpoints and its identity theory identification. -/
def markedChartPoint (y : OriginalEndpoint) :
    ChartPoint (R := ℤ) (S := ℤ) family shape same homEdge .source fixed :=
  ⟨chosen, theoryIdentification, reindexAbsolute chartFixedModel_eq (absoluteEquiv.symm y)⟩

/-- The point map in the whole chart applies the actual coefficient map
to the recovered marked point on the same original component. -/
theorem markedChartPoint_reduction (y : OriginalEndpoint) :
    chartCoefficientPoint family shape same homEdge .source fixed reduction (markedChartPoint y) =
      ⟨chosen, theoryIdentification, reindexAbsolute chartFixedModel_eq
        (reduceAbsolute originalFixedModel (absoluteEquiv.symm y))⟩ :=
  congrArg (fun p => (⟨chosen, theoryIdentification, p⟩ :
    ChartPoint (R := ℤ) (S := ZMod 3) family shape same homEdge .source fixed))
    (reduceAbsolute_reindex chartFixedModel_eq (absoluteEquiv.symm y))

/-- Specialization of the whole coefficient natural isomorphism to the
actual original marked point, including its fixed endpoint identification. -/
def markedCoefficientComparison (y : OriginalEndpoint) :
    letI := indexedSemanticGroupoid (R := ℤ) family shape same index
    letI := indexedSemanticGroupoid (R := ZMod 3) family shape same index
    chartEndpointObjectEquiv (S := ZMod 3) family shape same index homEdge .source fixed
      (chartCoefficientPoint family shape same homEdge .source fixed reduction (markedChartPoint y)) ≅
      (endpointCoefficientFunctor family shape same index homEdge .source fixed reduction).obj
        (chartEndpointObjectEquiv (S := ℤ) family shape same index homEdge .source fixed
          (markedChartPoint y)) :=
  (chartEndpointCoefficientNaturality family shape same index homEdge .source fixed reduction).app
    (markedChartPoint y)

/-- Read the same marked forward entry of the original presentation
over a test algebra. -/
private def markerValue {S : Type} [CommRing S] [Algebra ℤ S] (p : At originalFixedModel S) :
    Fin 1 → S :=
  letI : Algebra CoefficientRing S := p.1.toRingHom.toAlgebra
  fun j => MvPolynomial.aeval p.2.val (parameterEvaluation j)

/-- The marked forward entry changes by the actual map of test algebras. -/
private theorem markerValue_reduction (p : At originalFixedModel ℤ) :
    markerValue (reduceAbsolute originalFixedModel p) = fun j => reduction (parameterValue p j) := by
  letI : Algebra CoefficientRing ℤ := p.1.toRingHom.toAlgebra
  letI : Algebra CoefficientRing (ZMod 3) := (reduction.comp p.1).toRingHom.toAlgebra
  let g : ℤ →ₐ[CoefficientRing] ZMod 3 := ⟨reduction.toRingHom, fun _ => rfl⟩
  funext j
  exact (MvPolynomial.comp_aeval_apply p.2.val g (parameterEvaluation j)).symm

/-- The original identity identification gives the integer mark one. -/
private theorem targetMarker :
    parameterValue (absoluteEquiv.symm targetEndpoint) = (fun _ => (1 : ℤ)) := by
  rw [chart_value_of_original]
  funext _
  exact congrFun (endpointAtIdentity_apply SortName.parameter (fun _ => 1)) (0 : Fin 1)

/-- The original full sign identification gives the integer mark minus one. -/
private theorem sourceMarker :
    parameterValue (absoluteEquiv.symm sourceEndpoint) = (fun _ => (-1 : ℤ)) := by
  rw [chart_value_of_original]
  funext _
  change endpointAtSign.hom.val.app ℤ SortName.parameter (fun _ => 1) (0 : Fin 1) = -1
  rw [endpointAtSign_apply]
  change parameterSignBasis⁻¹.natural.app ℤ SortName.parameter (fun _ => 1) (0 : Fin 1) = -1
  rw [PolynomialBasisFamily.natural_app (sig := ActualModelExamples.signature) (parameterSignBasis⁻¹)]
  norm_num [parameterSignBasis, parameterSignMatrix]

/-- Read the marked coordinate at the coefficient-changed whole chart
point of the given original endpoint. -/
def reducedMarkerValue (y : OriginalEndpoint) : Fin 1 → ZMod 3 :=
  markerValue (reduceAbsolute originalFixedModel (absoluteEquiv.symm y))

/-- The identity and sign marks stay distinct after reduction modulo three.
The original condition asks for a unit whose value is one. -/
theorem reduced_target_and_source :
    reducedMarkerValue targetEndpoint = (fun _ => (1 : ZMod 3)) ∧
      reducedMarkerValue sourceEndpoint = (fun _ => (-1 : ZMod 3)) ∧
      reducedMarkerValue targetEndpoint ∈ PolynomialEvaluationChart.valueLocus
        parameterEquation parameterUnit (ZMod 3) ∧
      reducedMarkerValue sourceEndpoint ∉ PolynomialEvaluationChart.valueLocus
        parameterEquation parameterUnit (ZMod 3) := by
  have target : reducedMarkerValue targetEndpoint = (fun _ => (1 : ZMod 3)) := by
    rw [reducedMarkerValue, markerValue_reduction, targetMarker]
    simp only [map_one]
  have source : reducedMarkerValue sourceEndpoint = (fun _ => (-1 : ZMod 3)) := by
    rw [reducedMarkerValue, markerValue_reduction, sourceMarker]
    simp only [map_neg, map_one]
  refine ⟨target, source, ?_, ?_⟩
  · rw [target]
    constructor
    · intro j
      simp only [parameterEquation, map_sub, MvPolynomial.aeval_X, map_one, sub_self]
    · intro j
      simpa only [parameterUnit, MvPolynomial.aeval_X] using (show IsUnit (1 : ZMod 3) from isUnit_one)
  · rw [source]
    intro h
    have h₀ := h.1 (0 : Fin 1)
    have impossible : (-1 : ZMod 3) - 1 ≠ 0 := by decide
    exact impossible (by simpa only [parameterEquation, map_sub, MvPolynomial.aeval_X, map_one] using h₀)

/-- Place the same coefficient map and relative matrix tuple on the
original identity theory component of the whole chart. -/
private def includeReducedMarkedPoint (x : At originalFixedModel (ZMod 3)) :
    ChartPoint (R := ℤ) (S := ZMod 3) family shape same homEdge .source fixed :=
  ⟨chosen, theoryIdentification, reindexAbsolute chartFixedModel_eq x⟩

/-- Equality on the original identity component retains the coefficient map
and both relative matrix arrays. -/
private theorem includeReducedMarkedPoint_injective : Function.Injective includeReducedMarkedPoint := by
  intro x y h
  change (⟨chosen, theoryIdentification, reindexAbsolute chartFixedModel_eq x⟩ :
    ChartPoint (R := ℤ) (S := ZMod 3) family shape same homEdge .source fixed) =
      ⟨chosen, theoryIdentification, reindexAbsolute chartFixedModel_eq y⟩ at h
  have h₁ := eq_of_heq (Sigma.mk.inj h).2
  have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
  have cancel {M N : NaturalModels ℤ (quadraticSpec.theory vertex)} (e : M = N)
      {a b : At M (ZMod 3)} (he : reindexAbsolute e a = reindexAbsolute e b) : a = b := by
    cases e
    exact he
  exact cancel chartFixedModel_eq h₂

/-- A point of the existing marked condition chart over the test ring `ZMod 3`. -/
abbrev ReducedMarkedSchemePoint :=
  specOver (k := ℤ) (ZMod 3) ⟶ markedChart.schemeOverBase (R := ℤ)

/-- The original relative tuples over each coefficient map with the marked condition imposed. -/
private abbrev ReducedGoodPoint :=
  Σ f : CoefficientRing →ₐ[ℤ] ZMod 3,
    letI : Algebra CoefficientRing (ZMod 3) := f.toRingHom.toAlgebra
    {x : (chart (R := ℤ) quadraticSpec vertex endpointRank endpointModel).Point (R := ZMod 3) //
      (fun j => MvPolynomial.aeval x.val (parameterEvaluation j)) ∈
        PolynomialEvaluationChart.valueLocus (k := CoefficientRing) chartEquation chartUnit (ZMod 3)}

/-- A scheme point of the same affine chart recovers the original candidate
coefficient map and the entire relative matrix tuple satisfying the condition. -/
private def reducedSchemeGoodPointEquiv : ReducedMarkedSchemePoint ≃ ReducedGoodPoint :=
  (markedChart.affineSchemePointEquiv (R := ℤ) (S := ZMod 3)).trans
    (Equiv.sigmaCongrRight (fun f => by
      letI : Algebra CoefficientRing (ZMod 3) := f.toRingHom.toAlgebra
      exact goodPointEquiv quadraticSpec vertex endpointRank endpointModel
        parameterEvaluation chartEquation chartUnit))

/-- Read the full tuple of a mod-three scheme point in the original whole chart. -/
def reducedSchemeChartPoint (p : ReducedMarkedSchemePoint) :
    ChartPoint (R := ℤ) (S := ZMod 3) family shape same homEdge .source fixed :=
  let x := reducedSchemeGoodPointEquiv p
  includeReducedMarkedPoint ⟨x.1, x.2.val⟩

/-- On the reduced test ring the same chart equations express the original
vanishing and unit condition on the marked carrier. -/
private theorem reduced_chart_locus_iff [Algebra CoefficientRing (ZMod 3)] (v : Fin 1 → ZMod 3) :
    v ∈ PolynomialEvaluationChart.valueLocus (k := CoefficientRing) chartEquation chartUnit (ZMod 3) ↔
      v ∈ PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 3) := by
  have equation (i : Fin 1) :
      MvPolynomial.aeval v (chartEquation i) = MvPolynomial.aeval v (parameterEquation i) := by
    simp only [chartEquation, parameterEquation, map_sub, map_one,
      MvPolynomial.map_X, MvPolynomial.aeval_X]
  have unit (i : Fin 1) :
      MvPolynomial.aeval v (chartUnit i) = MvPolynomial.aeval v (parameterUnit i) := by
    simp only [chartUnit, parameterUnit, MvPolynomial.map_X, MvPolynomial.aeval_X]
  change ((∀ i, MvPolynomial.aeval v (chartEquation i) = 0) ∧
    ∀ i, IsUnit (MvPolynomial.aeval v (chartUnit i))) ↔
    (∀ i, MvPolynomial.aeval v (parameterEquation i) = 0) ∧
    ∀ i, IsUnit (MvPolynomial.aeval v (parameterUnit i))
  simp only [equation, unit]

/-- The coefficient-changed original endpoint tuple is recovered by a map
from `Spec (ZMod 3)` to the original marked chart exactly when its mark
satisfies the original finite equation and unit. -/
theorem reducedSchemeChartPoint_exists_iff (y : OriginalEndpoint) :
    (∃ p : ReducedMarkedSchemePoint, reducedSchemeChartPoint p =
      chartCoefficientPoint family shape same homEdge .source fixed reduction (markedChartPoint y)) ↔
      reducedMarkerValue y ∈ PolynomialEvaluationChart.valueLocus
        parameterEquation parameterUnit (ZMod 3) := by
  let x := reduceAbsolute originalFixedModel (absoluteEquiv.symm y)
  have reduced :
      chartCoefficientPoint family shape same homEdge .source fixed reduction (markedChartPoint y) =
        includeReducedMarkedPoint x := markedChartPoint_reduction y
  rw [reduced]
  constructor
  · rintro ⟨p, hp⟩
    let q := reducedSchemeGoodPointEquiv p
    have hx : (⟨q.1, q.2.val⟩ : At originalFixedModel (ZMod 3)) = x :=
      includeReducedMarkedPoint_injective hp
    change markerValue x ∈ _
    rw [← hx]
    letI : Algebra CoefficientRing (ZMod 3) := q.1.toRingHom.toAlgebra
    exact (reduced_chart_locus_iff _).mp q.2.property
  · intro h
    letI : Algebra CoefficientRing (ZMod 3) := x.1.toRingHom.toAlgebra
    let q : ReducedGoodPoint := ⟨x.1, ⟨x.2, (reduced_chart_locus_iff _).mpr h⟩⟩
    refine ⟨reducedSchemeGoodPointEquiv.symm q, ?_⟩
    rw [reducedSchemeChartPoint, Equiv.apply_symm_apply]

/-- The original identity endpoint reduces to a point of the same marked
chart, and the original sign endpoint reduces to a tuple outside its image. -/
theorem reducedSchemeChartPoint_target_and_source :
    (∃ p : ReducedMarkedSchemePoint, reducedSchemeChartPoint p =
      chartCoefficientPoint family shape same homEdge .source fixed reduction
        (markedChartPoint targetEndpoint)) ∧
    ¬ (∃ p : ReducedMarkedSchemePoint, reducedSchemeChartPoint p =
      chartCoefficientPoint family shape same homEdge .source fixed reduction
        (markedChartPoint sourceEndpoint)) :=
  ⟨(reducedSchemeChartPoint_exists_iff targetEndpoint).mpr reduced_target_and_source.2.2.1,
    fun h => reduced_target_and_source.2.2.2 ((reducedSchemeChartPoint_exists_iff sourceEndpoint).mp h)⟩

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples.MarkedEndpoint
