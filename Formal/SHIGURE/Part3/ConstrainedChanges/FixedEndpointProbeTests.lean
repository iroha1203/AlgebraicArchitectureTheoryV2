import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialMixedEndpointProperContextExample
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextRetainedPullback

/-! # Comparison invariance at a fixed mixed endpoint

## Implementation notes

Construction 8.8 uses invariance to give an evaluation into a discrete
category. Keep the source marking and its cross-index comparison unchanged.
Constant polynomials with no matrix slots isolate the index dependence.
The same test on the proper context uses the image of the original arrow.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedEndpointContextExample

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals
  PolynomialIndexedMixedFixture PolynomialIndexedMixedIndex PolynomialIndexedMixedNativeExample
  PolynomialIndexedMixedContextInputExample PolynomialIndexedMixedProperContextInput
  FinitePolynomialConditionalAffine

/-- For Construction 8.8 the mixed index supplies an invertible arrow
between the two original integral diagrams' indices. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid
/-- Use the same arrows for the underlying index category when forming
the actual fixed-endpoint comparison of Construction 8.8. -/
local instance : Category.{0} Bool := twoIndexGroupoid.toCategory

local notation "same" => fun _ : Bool => (rfl : shape = shape)
local notation "side" => EndpointChoice.source

/-- The prescribed record in Construction 8.8 is the target of the mixed comparison. -/
private def prescribed : IndexedSemanticDiagram spec (R := ℤ) := ⟨true, diagram true⟩

/-- Construction 8.8 test data. The supplied Boolean selects the constant
polynomial at each index before evaluation on the integral diagram. -/
private def indicator (P : Bool → PolynomialDiagramSpec ℤ) (h : ∀ i, (P i).shape = shape)
    (j : Bool) (b : Bool → Bool) :
    IndexedEndpointPolynomialProbes (S := ℤ) P shape h
      (selectedVertex shape edge side) j 1 where
  ForwardSlot _ := Empty
  ReverseSlot _ := Empty
  forward _ := Empty.elim
  reverse _ := Empty.elim
  polynomial i _ := if b i then 1 else 0

/-- Evaluate the indicator of Construction 8.8 at either integral diagram
family. The empty slots leave just the constant at the record's own index. -/
private theorem indicator_value {P : Bool → PolynomialDiagramSpec ℤ}
    {h : ∀ i, (P i).shape = shape} (T : OriginalDiagramIndex P shape h)
    (E : IndexedSemanticDiagram P (R := ℤ)) (b : Bool → Bool) :
    letI := indexedSemanticGroupoid (R := ℤ) P shape h T
    ∀ (x : EndpointFiber (FinitePolynomialConditional.endpoint (R := ℤ) P shape h T edge side)
        ((FinitePolynomialConditional.endpoint (R := ℤ) P shape h T edge side).obj E)) (l : Fin 1),
      fixedEndpointProbeValue T edge side E (K := ℤ) (indicator P h E.1 b) x l =
        if b x.fst.1 then 1 else 0 := by
  letI := indexedSemanticGroupoid (R := ℤ) P shape h T
  intro x l
  rw [fixedEndpointProbeValue_formula, IndexedEndpointPolynomialProbes.value_apply]
  by_cases hb : b x.fst.1 = true
  · simp only [indicator, if_pos hb, MvPolynomial.eval₂_one]
  · simp only [indicator, if_neg hb, MvPolynomial.eval₂_zero]

local notation "invariant" => fixedEndpointProbesInvariant spec shape same originalIndex
  edge side (K := ℤ) prescribed
local notation "originalProbe" => indicator spec same (Sigma.fst prescribed)

/-- Construction 8.8 positive test. Every comparison preserves the same
constant one, independently of the particular endpoint identification. -/
theorem constantOne_invariant : invariant (originalProbe (fun _ => true)) := by
  intro x y _
  funext l
  rw [indicator_value, indicator_value]

/-- Construction 8.8 negative test. The given mixed arrow changes the index,
so the index indicator cannot define a discrete evaluation on this fiber. -/
theorem indexIndicator_not_invariant : ¬ invariant (originalProbe id) := by
  intro h
  have bad := congrFun (h (x := mixedMarkedSource.1) (y := mixedMarkedTarget.1)
    mixedMarkedComparison.hom) 0
  rw [indicator_value, indicator_value] at bad
  change (0 : ℤ) = 1 at bad
  exact zero_ne_one bad

local notation "Pc" => indexedDiagramContextSpecs spec mixedProperU fiberPathTrees mixedProperPathsClosed
  mixedProperFixedSorts mixedProperFixedTotals mixedProperFixedQuantities mixedProperExtraSupport mixedProperUnitSupport
local notation "Tc" => indexedContextOriginalDiagramIndex spec shape same originalIndex mixedProperU
  fiberPathTrees mixedProperPathsClosed mixedProperFixedSorts mixedProperFixedTotals
  mixedProperFixedQuantities mixedProperExtraSupport mixedProperUnitSupport mixedProperContextInput
local notation "Ec" => indexedContextObject spec mixedProperU fiberPathTrees mixedProperPathsClosed
  mixedProperFixedSorts mixedProperFixedTotals mixedProperFixedQuantities mixedProperExtraSupport
  mixedProperUnitSupport prescribed
local notation "retainedInvariant" => fixedEndpointProbesInvariant Pc shape same Tc
  edge side (K := ℤ) Ec
local notation "retainedProbe" => indicator Pc same (Ec).1

/-- Construction 8.8 after the proper context restriction of Corollary 8.9.
The constant polynomial is invariant on the entire restricted fiber. -/
theorem retained_constant_one_invariant : retainedInvariant (retainedProbe (fun _ => true)) := by
  intro x y _
  funext l
  rw [indicator_value, indicator_value]

/-- Construction 8.8 after the same restriction. The mapped mixed comparison
still changes the index from false to true, separating the two values. -/
theorem retained_index_indicator_not_invariant : ¬ retainedInvariant (retainedProbe id) := by
  intro h
  have bad := congrFun (h (x := mixedContextFunctor.obj mixedMarkedSource)
    (y := mixedContextFunctor.obj mixedMarkedTarget)
    (mixedContextFunctor.map mixedMarkedComparison)) 0
  rw [indicator_value, indicator_value] at bad
  change (0 : ℤ) = 1 at bad
  exact zero_ne_one bad

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedEndpointContextExample
