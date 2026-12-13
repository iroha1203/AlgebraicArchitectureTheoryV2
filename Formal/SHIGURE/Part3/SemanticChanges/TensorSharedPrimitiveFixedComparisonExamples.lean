import Formal.SHIGURE.Part3.SemanticChanges.TensorSharedPrimitiveFixedComparisons
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumersExamples

/-! # Strict comparisons over the original fixed integral tensor reduct -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory NativeGateExamples NativeFixedTotalGate

/-- Choose the unique theory index for the fixed translation of Theorem 7.6. -/
private abbrev index : Index.{0} := Discrete.mk PUnit.unit

/-- Use the original representative of the identity at the chosen theory. -/
private abbrev program := representative (𝟙 index)
/-- The shared vocabulary is retained by that same representative. -/
private abbrev kept := sharedWitness (𝟙 index)

/-- Pull back models in the fiber of the specified shared reduct. -/
private abbrev fixedPullback :=
  SharedPrimitiveChange.pullback program fixedNames fixedNames kept scalars sharedData

/-- Recover the native fixed map from its primitive linear components. -/
private abbrev primitiveRead :=
  SharedPrimitiveChange.primitiveMapEquiv program fixedNames fixedNames kept scalars sharedData

/-- Use the original integral model with its shared data fixed at both endpoints. -/
private abbrev source := fixedObject scalars

/-- Identify its pullback using equality of the underlying models in the fixed fiber. -/
private def targetIdentification : source ≅ fixedPullback.obj source :=
  eqToIso (Subtype.ext
    (Functor.congr_obj (modelPullback_identity theory scalars) source.val).symm)

/-- Transport the map of coefficient `a` to the target of the fixed translation. -/
private def horizontal (a : ℤ) : source ⟶ fixedPullback.obj source :=
  fixedMap scalars 0 a ≫ targetIdentification.hom

/-- Keep both endpoints fixed while varying the action on the variable sort. -/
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

/-- With the shared reduct fixed, the integral map of coefficient 3 satisfies
the carrier square of Theorem 7.6 with both endpoint identities. -/
theorem shared_identity_square :
    SharedPrimitiveChange.carrierSquare program fixedNames fixedNames kept scalars sharedData
      (strictObject 3).1 (strictObject 3).1 (Iso.refl _) (Iso.refl _) := by
  let e := SharedPrimitiveChange.comparisonHomEquiv program fixedNames fixedNames kept scalars
    sharedData (strictObject 3).1 (strictObject 3).1
  let comparison := e.symm (𝟙 _)
  have left : comparison.sourceIso = Iso.refl _ := by apply Iso.ext; rfl
  have right : comparison.targetIso = Iso.refl _ := by apply Iso.ext; rfl
  simpa only [left, right] using comparison.comm

/-- Agreement on the shared reduct does not make the identity pair a comparison
between the original variable actions of coefficients 3 and 5. -/
theorem shared_identity_square_rejected :
    ¬ SharedPrimitiveChange.carrierSquare program fixedNames fixedNames kept scalars sharedData
      (strictObject 3).1 (strictObject 5).1 (Iso.refl _) (Iso.refl _) := by
  intro square
  let g := SharedPrimitiveChange.comparisonHomEquiv program fixedNames fixedNames kept scalars
    sharedData (strictObject 3).1 (strictObject 5).1 ⟨Iso.refl _, Iso.refl _, square⟩
  apply shared_distinct_variable_maps_no_strict_comparison.false
  exact ⟨g, IsHomLift.map (FixedPrimitiveChange.endpoints primitiveRead) g⟩

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
