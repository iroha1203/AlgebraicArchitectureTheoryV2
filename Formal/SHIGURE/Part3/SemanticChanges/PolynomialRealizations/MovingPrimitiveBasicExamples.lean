import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPrimitiveAmbient
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveBasicExamples

/-! # Independent actual endpoints and fixed-data inputs for a moving chart

The fixed signature contains both parameter and observation-value carriers,
and the nullary zero primitive. Both endpoints are the original Lawful x²+p
model. Identity preserves them, while state doubling fixes all shared data
but fails the original nonlinear quantity. Their coefficient arrays are
independently extracted from the actual model, before any universal ideal.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.MovingPrimitiveBasicExamples

open ActualModelExamples LinearPrimitiveBasicExamples UniversalLinearMatrixBasicExamples
  BoundedPrimitiveBasicExamples

/-- The two fixed carrier roles and the original zero primitive form a closed signature. -/
def fixedSignature : Signature.{0} where
  SortType := Bool
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[], false⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- Proposition 7.9's closed fixed vocabulary contains no relation primitives. -/
instance : IsEmpty fixedSignature.Rel := ⟨fun r => nomatch r⟩
/-- Partial primitives are absent in the fixed polynomial vocabulary of Proposition 7.9. -/
instance : IsEmpty fixedSignature.Partial := ⟨fun p => nomatch p⟩

/-- Include parameter and observation value once, with the nullary zero's output fixed. -/
def fixedNames : Subsignature fixedSignature signature :=
  ⟨{ onSort := fun b => match (show Bool from b) with
       | false => .parameter
       | true => .value
     onTotal := fun _ => .zero
     onRel := fun r => nomatch r
     onPartial := fun p => nomatch p
     onQuantity := fun q => nomatch q
     totalArity _ := rfl
     relInputs r := nomatch r
     partialArity p := nomatch p
     quantityArity q := nomatch q },
    ⟨(fun a b h => by cases a <;> cases b <;> cases h <;> rfl),
      (fun a b _ => by cases a; cases b; rfl),
      (fun r _ _ => nomatch r), (fun p _ _ => nomatch p), (fun q _ _ => nomatch q)⟩⟩

/-- Fixed primitive values are specified independently of either endpoint. -/
def fixedNatural : NaturalStructure ℤ fixedSignature (fun _ => 1) where
  total _ :=
    { app := fun _ _ _ _ _ => 0
      naturality := fun φ _ _ => map_zero φ }
  quantity q := nomatch q

/-- Both endpoints share the actual named data and the prescribed ranks. -/
def fixedData : MovingFixedData ℤ (Interpretation.identity theory)
    (fun _ => 1) (fun _ => 1) fixedSignature (fun _ => 1) where
  sourceNames := fixedNames
  targetNames := fixedNames
  data := fixedNatural
  sourceRanks _ := rfl
  targetRanks _ := rfl
  sharedSorts _ := rfl

/-- The original independent natural model really has the chosen closed reduct. -/
theorem natural_restrict_fixed : natural.restrict fixedNames.val = fixedNatural := by
  apply NaturalStructure.ext
  · funext op
    apply ConstrainedChanges.PolynomialNaturalMaps.NaturalMap.ext
    intro U inst alg
    funext x j
    rfl
  · funext q
    exact nomatch q

/-- The source's fixed equations are not a hand-supplied actual-reduct certificate. -/
theorem source_fixed :
    FixedPolynomialReduct fixedData.sourceNames.val fixedData.sourceRanks natural fixedData.data := by
  apply (fixedPolynomialReduct_iff_actual_reduct _ _ _ _).2
  intro U inst alg
  rw [← NaturalStructure.toStructure_restrict]
  change (natural.restrict fixedNames.val).toStructure U = fixedNatural.toStructure U
  rw [natural_restrict_fixed]

/-- Identity supplies every shared matrix component of an actual free point. -/
theorem identity_fixed : fixedMatrices fixedData.fixedSorts fixedData.fixedRanks
    identityChange.val.matrices := by
  apply (fixesSharedSorts_iff_fixedMatrices _ _ _).1
  intro U inst alg s hs x j
  rfl

/-- Doubling state leaves both fixed carrier roles unchanged. -/
theorem stateDoubling_fixed : fixedMatrices fixedData.fixedSorts fixedData.fixedRanks
    stateDoublingFamily.matrices := by
  apply (fixesSharedSorts_iff_fixedMatrices _ _ _).1
  rintro U inst alg s ⟨b, rfl⟩ x j
  cases b <;> rfl

/-- Independently extracted endpoint arrays and an independently given actual identity. -/
def identityRawPoint : MovingRawPoint quadraticBounds quadraticBounds fixedData ℤ :=
  ⟨quadraticCoefficients, quadraticCoefficients, identityChange.val.matrices, identity_fixed⟩

/-- The same lawful, bounded, fixed endpoints also admit a nonpreserving free candidate. -/
def doublingRawPoint : MovingRawPoint quadraticBounds quadraticBounds fixedData ℤ :=
  ⟨quadraticCoefficients, quadraticCoefficients, stateDoublingFamily.matrices, stateDoubling_fixed⟩

/-- The positive free point preserves the original actual primitives at every algebra. -/
theorem identityRawPoint_preserves : StructureLinearPreservesAll (Interpretation.identity theory)
    natural natural identityRawPoint.2.2.val.toNatural := by
  change StructureLinearPreservesAll _ _ _ identityChange.val.matrices.toNatural
  rw [NaturalLinearStateFamily.toNatural_matrices]
  exact StructureLinearBasicExamples.identity_preserves

/-- Having correct Laws, fixed data and bounds is insufficient for the negative free point. -/
theorem doublingRawPoint_not_preserves : ¬ StructureLinearPreservesAll (Interpretation.identity theory)
    natural natural doublingRawPoint.2.2.val.toNatural := by
  change ¬ StructureLinearPreservesAll _ _ _ stateDoublingFamily.matrices.toNatural
  rw [NaturalLinearStateFamily.toNatural_matrices]
  exact StructureLinearBasicExamples.stateDoubling_not_preserves

end SHIGURE.PolynomialRealizations.MovingPrimitiveBasicExamples
