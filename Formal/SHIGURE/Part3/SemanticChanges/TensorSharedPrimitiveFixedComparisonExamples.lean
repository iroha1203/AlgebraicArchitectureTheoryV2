import Formal.SHIGURE.Part3.SemanticChanges.TensorSharedPrimitiveFixedComparisons

/-! # Strict comparisons over the original fixed integral tensor reduct -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory NativeGateExamples NativeFixedTotalGate

private abbrev index : Index.{0} := Discrete.mk PUnit.unit

private abbrev program := representative (𝟙 index)
private abbrev kept := sharedWitness (𝟙 index)

private abbrev fixedPullback :=
  SharedPrimitiveChange.pullback program fixedNames fixedNames kept scalars sharedData

private abbrev primitiveRead :=
  SharedPrimitiveChange.primitiveMapEquiv program fixedNames fixedNames kept scalars sharedData

private abbrev source := fixedObject scalars

private def targetIdentification : source ≅ fixedPullback.obj source :=
  eqToIso (Subtype.ext
    (Functor.congr_obj (modelPullback_identity theory scalars) source.val).symm)

private def horizontal (a : ℤ) : source ⟶ fixedPullback.obj source :=
  fixedMap scalars 0 a ≫ targetIdentification.hom

private def strictObject (a : ℤ) : FixedPrimitiveChange.StrictEndpointFiber primitiveRead source source :=
  FixedPrimitiveChange.strictEndpointObject primitiveRead (horizontal a)

/-- The new strict fiber keeps the whole original native fixed map, with the
original native transport along the identity translation. -/
theorem shared_strict_original_map :
    FixedPrimitiveChange.strictEndpointHom primitiveRead (strictObject 3) =
      fixedMap scalars 0 3 ≫ targetIdentification.hom :=
  FixedPrimitiveChange.strictEndpointHom_strictEndpointObject primitiveRead (horizontal 3)

/-- Two original maps agreeing on the whole shared reduct have no strict
comparison when their actions on the other variable carrier differ. -/
theorem shared_distinct_variable_maps_no_strict_comparison : IsEmpty (strictObject 3 ⟶ strictObject 5) := by
  refine ⟨fun f => ?_⟩
  have same := FixedPrimitiveChange.strictEndpointHom_invariant primitiveRead f
  rw [strictObject, strictObject, FixedPrimitiveChange.strictEndpointHom_strictEndpointObject,
    FixedPrimitiveChange.strictEndpointHom_strictEndpointObject] at same
  have sameNative := (cancel_mono targetIdentification.hom).1 same
  have values := congrArg (fun h : source ⟶ source => h.val.hom.onSort (some true) (1 : ℤ)) sameNative
  change (3 : ℤ) * 1 = 5 * 1 at values
  norm_num at values

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
