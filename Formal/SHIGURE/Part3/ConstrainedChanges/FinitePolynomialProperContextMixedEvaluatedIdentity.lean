import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFamilyEvaluatedComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextMatrixEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCoefficientModFourReduction

/-! # Nonflat reduction of the original evaluated proper context -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedProperContextExample
  PolynomialIndexedCoefficients ActualModelExamples
  FinitePolynomialConditionalAffine FinitePolynomialConditionalAffine.FullOriginalExamples

/-- The original rich diagram uses its singleton translation index. -/
private abbrev I := Discrete PUnit.{1}

local notation "P" => fun _ : I => finiteSpec
local notation "Q" => finiteSpec.shape
local notation "same" => fun _ : I => (rfl : finiteSpec.shape = finiteSpec.shape)
local notation "T" => constantOriginalDiagramIndex finiteSpec I
local notation "U" => fun _ : I => properU
local notation "trees" => fun _ : I => pathTrees
local notation "closed" => fun _ : I => proper_closed
local notation "srt" => fun _ : I => fixedSorts
local notation "tot" => fun _ : I => fixedTotals
local notation "qty" => fun _ : I => fixedQuantities
local notation "ext" => fun _ : I => extraSupport
local notation "unt" => fun _ : I => unitSupport
local notation "A" => properOriginalContextInput

local notation "Pc" => indexedDiagramContextSpecs (P) (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt)
local notation "Tc" => indexedContextOriginalDiagramIndex (P) (Q) (same) (T) (U)
  (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A)
local notation "ctx" => indexedContextObject (P) (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt)

local notation "reduce" => modFourToModTwo
local notation "coeff" => object (P) reduce properMatrixRecord
local notation "left" => (ctx) coeff
local notation "right" => object (Pc) reduce ((ctx) properMatrixRecord)
local notation "Fs" => FinitePolynomialConditional.endpoint (R := ZMod 2) (P) (Q) (same) (T)
  properMatrixEdge EndpointChoice.source
local notation "Fsc" => FinitePolynomialConditional.endpoint (R := ZMod 2) (Pc) (Q) (same) (Tc)
  properMatrixEdge EndpointChoice.source

/-- Use the original index action modulo two to form the source fiber before context restriction in
Corollary 8.9. -/
local instance : Groupoid (IndexedSemanticDiagram (P) (R := ZMod 2)) :=
  indexedSemanticGroupoid (R := ZMod 2) (P) (Q) (same) (T)

/-- Use the supported index action modulo two to evaluate both orders of transport in the restricted
fiber of Corollary 8.9. -/
local instance : Groupoid (IndexedSemanticDiagram (Pc) (R := ZMod 2)) :=
  indexedSemanticGroupoid (R := ZMod 2) (Pc) (Q) (same) (Tc)

/-- The discrete singleton index in this instance of Definition 8.5 identifies the indices of any
two reduced diagrams. -/
local instance : Subsingleton I where
  allEq i j := congrArg Discrete.mk (Subsingleton.elim i.as j.as)

/-- Use discreteness of the chosen index to eliminate loops in the proof of probe invariance for
Construction 8.8. -/
private theorem indexIdentity (i : I) (f : i ⟶ i) : f = 𝟙 i := Subsingleton.elim _ _

/-- Use the same original prescribed basis after the nonflat scalar change. -/
private abbrev reducedOriginalProbes :=
  fixedEndpointTwoEntryProbes (S := ZMod 2) finiteSpec false (Sigma.fst properMatrixRecord)
    properOriginalParameter

/-- Use the same retained parameter basis in each coefficient/context order. -/
private abbrev reducedRetainedProbes :=
  fixedEndpointTwoEntryProbes (S := ZMod 2) ((Pc) (Sigma.fst properMatrixRecord)) false
    (Sigma.fst properMatrixRecord) (properRetainedParameter (Sigma.fst properMatrixRecord))

/-- Match the unique retained forward and inverse slots modulo two to transport both probe
polynomials in Corollary 8.9. -/
private def reducedSlots :
    IndexedEndpointPolynomialProbeSupport (P) (Q) (same) properMatrixEdge EndpointChoice.source
      (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) coeff
      reducedOriginalProbes reducedRetainedProbes where
  forwardSlot _ _ := PUnit.unit
  reverseSlot _ _ := PUnit.unit
  forward_retained _ _ := rfl
  reverse_retained _ _ := rfl
  polynomial_lift i l := by
    by_cases h : l = 0
    · simp only [fixedEndpointTwoEntryProbes, if_pos h,
        MvPolynomial.map_X, MvPolynomial.rename_X, Sum.map_inl]
    · simp only [fixedEndpointTwoEntryProbes, if_neg h,
        MvPolynomial.map_X, MvPolynomial.rename_X, Sum.map_inr]

/-- Trivial index loops make the original two entries invariant under source fiber comparisons, as
required by Construction 8.8. -/
private theorem reducedOriginalInvariant
    {x y : EndpointFiber (Fs) ((Fs).obj coeff)} (f : x ⟶ y) :
    fixedEndpointProbeValue (T) properMatrixEdge EndpointChoice.source coeff
        (K := ZMod 2) reducedOriginalProbes x =
      fixedEndpointProbeValue (T) properMatrixEdge EndpointChoice.source coeff
        (K := ZMod 2) reducedOriginalProbes y :=
  constantFixedEndpointTwoEntry_comparison finiteSpec (T) indexIdentity (ZMod 2)
    properMatrixEdge EndpointChoice.source coeff ⟨⟨false, rfl⟩, false⟩ (0 : Fin 1) f

/-- Use the trivial index loops at any retained diagram to verify Construction 8.8 for its two
parameter probes modulo two. -/
private theorem reducedRetainedInvariant
    (E : IndexedSemanticDiagram (Pc) (R := ZMod 2))
    {x y : EndpointFiber (Fsc) ((Fsc).obj E)} (f : x ⟶ y) :
    fixedEndpointProbeValue (Tc) properMatrixEdge EndpointChoice.source E
        (K := ZMod 2) (fixedEndpointTwoEntryProbes (S := ZMod 2) ((Pc) E.1) false E.1
          (properRetainedParameter E.1)) x =
      fixedEndpointProbeValue (Tc) properMatrixEdge EndpointChoice.source E
        (K := ZMod 2) (fixedEndpointTwoEntryProbes (S := ZMod 2) ((Pc) E.1) false E.1
          (properRetainedParameter E.1)) y :=
  constantFixedEndpointTwoEntry_comparison ((Pc) E.1) (Tc) indexIdentity (ZMod 2)
    properMatrixEdge EndpointChoice.source E ⟨⟨false, rfl⟩, false⟩ (0 : Fin 1) f

/-- Test the original equality and unit over the reduced coefficient ring. -/
private def reducedCondition : Set (Fin 2 → ZMod 2) :=
  (fun values _ => values (0 : Fin 2)) ⁻¹'
    PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 2)

local notation "sourceEvaluation" => markedEndpointCoefficientProbeEvaluation (P) (Q) (same) (T)
  properMatrixEdge EndpointChoice.source properMatrixRecord reduce (K := ZMod 2)
  reducedOriginalProbes reducedOriginalInvariant
local notation "leftConditional" => endpointCoefficientThenContextConditionalMap (P) (Q) (same) (T)
  properMatrixEdge EndpointChoice.source (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A)
  properMatrixRecord reduce properMatrixSupport (K := ZMod 2) reducedOriginalProbes
  reducedRetainedProbes reducedSlots reducedOriginalInvariant (reducedRetainedInvariant left) reducedCondition
local notation "rightConditional" => endpointContextThenCoefficientConditionalMap (P) (Q) (same) (T)
  properMatrixEdge EndpointChoice.source (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A)
  properMatrixRecord reduce properMatrixSupport (K := ZMod 2) reducedOriginalProbes
  reducedRetainedProbes reducedSlots reducedOriginalInvariant (reducedRetainedInvariant right) reducedCondition
local notation "leftStrict" => endpointCoefficientThenContextStrictMap (P) (Q) (same) (T)
  properMatrixEdge EndpointChoice.source (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A)
  properMatrixRecord reduce properMatrixSupport (K := ZMod 2) reducedOriginalProbes
  reducedRetainedProbes reducedSlots reducedOriginalInvariant (reducedRetainedInvariant left) reducedCondition
local notation "rightStrict" => endpointContextThenCoefficientStrictMap (P) (Q) (same) (T)
  properMatrixEdge EndpointChoice.source (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A)
  properMatrixRecord reduce properMatrixSupport (K := ZMod 2) reducedOriginalProbes
  reducedRetainedProbes reducedSlots reducedOriginalInvariant (reducedRetainedInvariant right) reducedCondition

/-- Evaluate the identity marking after reduction modulo two on the parameter basis to check the
forward entry in Corollary 8.9. -/
private theorem reducedOriginalIdentityForward :
    ((sourceEvaluation).obj (properMatrixMarkedRecord false)).as 0 = 1 := by
  let original := properMatrixOriginalRecord false
  let moved := (fixedDiagramEndpointCoefficient (P) (Q) (same) (T) properMatrixEdge
    EndpointChoice.source reduce properMatrixRecord).obj original
  have originalReadout : fixedEndpointAlphaAtShape (P) (Q) (same) (T) properMatrixEdge
      EndpointChoice.source properMatrixRecord original = Iso.refl _ :=
    fixedEndpointAlphaAtShape_of_shape (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
      properMatrixRecord properMatrixRecord (properModFourIdentification false)
  have movedReadout : fixedEndpointAlphaAtShape (P) (Q) (same) (T) properMatrixEdge
      EndpointChoice.source coeff moved =
        externalEndpointCoefficientIso (P) (Q) (same) reduce
          (D := properMatrixRecord) (E := properMatrixRecord) false
          (fixedEndpointAlphaAtShape (P) (Q) (same) (T) properMatrixEdge
            EndpointChoice.source properMatrixRecord original) :=
    fixedDiagramEndpointCoefficient_alpha (P) (Q) (same) (T) properMatrixEdge
      EndpointChoice.source reduce properMatrixRecord original
  change fixedEndpointProbeValue (T) properMatrixEdge EndpointChoice.source coeff
    (K := ZMod 2) reducedOriginalProbes moved 0 = 1
  simp only [fixedEndpointProbeValue_formula, IndexedEndpointPolynomialProbes.value,
    fixedEndpointTwoEntryProbes, ite_true, MvPolynomial.eval₂_X, endpointProbeValues,
    IndexedEndpointPolynomialProbes.forwardProbe]
  have chart := externalEndpointCoefficientIso_chart (P) (Q) (same) reduce
    (D := properMatrixRecord) (E := properMatrixRecord) false (Iso.refl _) (ZMod 2)
  rw [movedReadout, originalReadout, externalEndpointPointEquiv_apply]
  change endpointProbeCoordinate (ZMod 2) properOriginalParameter
    (externalEndpointPointReadout (P) (Q) (same)
      (D := coeff) (E := coeff) false
      (externalEndpointCoefficientIso (P) (Q) (same) reduce
        (D := properMatrixRecord) (E := properMatrixRecord) false (Iso.refl _))
      (ZMod 2) (endpointProbeBasis (ZMod 2) properOriginalParameter)) = 1
  rw [chart]
  letI : Algebra (ZMod 4) (ZMod 2) := Algebra.compHom (ZMod 2) modFourToModTwo.toRingHom
  let native := totalAtShape finiteSpec (Q) rfl properMatrixRecord.2 false
  let point := originalPointEquiv finiteSpec (Q) rfl (ZMod 2) properMatrixRecord.2 false
  let basis := endpointProbeBasis (ZMod 2) properOriginalParameter
  change endpointProbeCoordinate (ZMod 2) properOriginalParameter
    (point.symm (PolynomialIndexedPoints.map (R := ZMod 4) (ZMod 2) (𝟙 native) (point basis))) = 1
  rw [PolynomialIndexedPoints.map_id (R := ZMod 4) (ZMod 2) native, id_eq, Equiv.symm_apply_apply]
  change endpointProbeCoordinate (ZMod 2) properOriginalParameter
    (endpointProbeBasis (ZMod 2) properOriginalParameter) = 1
  unfold endpointProbeCoordinate endpointProbeBasis
  rw [dif_pos rfl]
  change (Pi.single (0 : Fin 1) (1 : ZMod 2) : Fin 1 → ZMod 2) 0 = 1
  exact Pi.single_eq_same (M := fun _ : Fin 1 => ZMod 2) (0 : Fin 1) 1

/-- The chosen accepted identity is the original whole marked record
with its evaluated forward and inverse parameter entries. -/
def properModFourMixedEvaluatedIdentity : EvaluatedFiber sourceEvaluation reducedCondition := by
  have accepted : ((sourceEvaluation).obj (properMatrixMarkedRecord false)).as ∈ reducedCondition := by
    change (fun _ : Fin 1 => ((sourceEvaluation).obj (properMatrixMarkedRecord false)).as 0) ∈
      PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 2)
    rw [reducedOriginalIdentityForward]
    constructor
    · intro j
      simp only [parameterEquation, map_sub, MvPolynomial.aeval_X, map_one, sub_self]
    · intro j
      simpa only [parameterUnit, MvPolynomial.aeval_X] using (show IsUnit (1 : ZMod 2) from isUnit_one)
  exact ⟨properMatrixMarkedRecord false, Discrete.mk ⟨_, accepted⟩, Iso.refl _⟩

/-- The same original rich identity record carries one permitted two-entry
witness through both orders and both strict displays under ℤ/4 → ℤ/2. -/
theorem properModFour_nonflat_mixed_identity_witness :
    (letI := modFourToModTwoAlgebra; ¬ Module.Flat (ZMod 4) (ZMod 2)) ∧
    ∃ x : EvaluatedFiber sourceEvaluation reducedCondition,
      x.fst = properMatrixMarkedRecord false ∧
      ((leftConditional).obj x).snd = x.snd ∧ ((rightConditional).obj x).snd = x.snd ∧
      ((leftStrict).obj x).snd = x.snd ∧ ((rightStrict).obj x).snd = x.snd :=
  ⟨modFourToModTwo_not_flat, properModFourMixedEvaluatedIdentity, rfl, rfl, rfl, rfl, rfl⟩

/-- The actual mixed comparison for the accepted original matrix fixture
under the same coefficient map and retained parameter probes. -/
def properModFourMixedEvaluatedComparison :=
  endpointCoefficientContextEvaluatedComparison (P) (Q) (same) (T)
    properMatrixEdge EndpointChoice.source (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A)
    properMatrixRecord reduce properMatrixSupport (K := ZMod 2) reducedOriginalProbes
    reducedRetainedProbes reducedSlots reducedOriginalInvariant (reducedRetainedInvariant right)
    reducedCondition

/-- Display the same actual comparison at the strict fixed endpoint of the
retained matrix fixture. -/
def properModFourMixedStrictComparison :=
  endpointCoefficientContextStrictComparison (P) (Q) (same) (T)
    properMatrixEdge EndpointChoice.source (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A)
    properMatrixRecord reduce properMatrixSupport (K := ZMod 2) reducedOriginalProbes
    reducedRetainedProbes reducedSlots reducedOriginalInvariant (reducedRetainedInvariant right)
    reducedCondition

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
