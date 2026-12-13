import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialMixedEndpointProperContextExample
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFamilyPullback

/-! # Comparison invariance at a fixed mixed endpoint

## Implementation notes

Construction 8.8 uses invariance to give an evaluation into a discrete
category. Keep the source marking and its cross-index comparison unchanged.
Constant polynomials with no matrix slots isolate the index dependence.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedEndpointContextExample

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals PolynomialIndexedOriginalDiagrams
  PolynomialIndexedMixedFixture PolynomialIndexedMixedIndex PolynomialIndexedMixedNativeExample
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
private def indicator (b : Bool → Bool) :
    IndexedEndpointPolynomialProbes (S := ℤ) spec shape same
      (selectedVertex shape edge side) true 1 where
  ForwardSlot _ := Empty
  ReverseSlot _ := Empty
  forward _ := Empty.elim
  reverse _ := Empty.elim
  polynomial i _ := if b i then 1 else 0

local notation "invariant" => fixedEndpointProbesInvariant spec shape same originalIndex
  edge side (K := ℤ) prescribed

/-- Construction 8.8 positive test. Every comparison preserves the same
constant one, independently of the particular endpoint identification. -/
theorem constantOne_invariant : invariant (indicator (fun _ => true)) := by
  intro x y _
  funext l
  simp only [fixedEndpointProbeValue_formula, IndexedEndpointPolynomialProbes.value_apply,
    indicator, ite_true, MvPolynomial.eval₂_one]

/-- Construction 8.8 negative test. The given mixed arrow changes the index,
so the index indicator cannot define a discrete evaluation on this fiber. -/
theorem indexIndicator_not_invariant : ¬ invariant (indicator id) := by
  intro h
  have bad := congrFun (h (x := mixedMarkedSource.1) (y := mixedMarkedTarget.1)
    mixedMarkedComparison.hom) 0
  rw [fixedEndpointProbeValue_formula, fixedEndpointProbeValue_formula,
    IndexedEndpointPolynomialProbes.value_apply, IndexedEndpointPolynomialProbes.value_apply] at bad
  change MvPolynomial.eval₂ _ _ (0 : MvPolynomial (Empty ⊕ Empty) _) =
    MvPolynomial.eval₂ _ _ (1 : MvPolynomial (Empty ⊕ Empty) _) at bad
  rw [MvPolynomial.eval₂_zero, MvPolynomial.eval₂_one] at bad
  exact zero_ne_one bad

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedEndpointContextExample
