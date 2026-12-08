import Formal.SHIGURE.Part3.SemanticChanges.TensorPrimitiveFixedComparisons
import Formal.SHIGURE.Part3.SemanticChanges.TensorSharedPrimitiveFixedComparisons
import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeExample

/-! # Comparison squares for the original specified integral maps

Both maps preserve the actual relation, the whole specified domain, the
partial value and the original shared constant. The identity pair is a
comparison for a map with itself and fails for the two distinct maps.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate

open CategoryTheory

private abbrev originalProgram := representative (𝟙 index)
private abbrev originalNames := names index
private abbrev originalData := (sharedData scalars).obj
private abbrev originalFixedModel := fixedObject scalars

private abbrev sharedPullback := RawShared.fixedPullback originalProgram originalNames originalNames
  (kept (𝟙 index)) (keptRelations (𝟙 index)) (keptPartials (𝟙 index)) scalars originalData

private abbrev primitiveRead := SharedPrimitiveChange.primitiveMapEquiv originalProgram
  originalNames originalNames (kept (𝟙 index)) (keptRelations (𝟙 index)) (keptPartials (𝟙 index))
  scalars originalData

private def nativeIdentification : model scalars ≅ (pullback originalProgram scalars).obj (model scalars) :=
  eqToIso (Functor.congr_obj (theory_identity theory scalars) (model scalars)).symm

private def fixedIdentification : originalFixedModel ≅ sharedPullback.obj originalFixedModel :=
  eqToIso (Subtype.ext (Functor.congr_obj (theory_identity theory scalars) originalFixedModel.val).symm)

private def nativeHorizontal (a : ℤ) :
    model scalars ⟶ (pullback originalProgram scalars).obj (model scalars) :=
  nativeMap scalars 0 a ≫ nativeIdentification.hom

private def fixedHorizontal (a : ℤ) : originalFixedModel ⟶ sharedPullback.obj originalFixedModel :=
  fixedMap scalars 0 a ≫ fixedIdentification.hom

private def primitiveChange (a : ℤ) : PrimitiveComparisonGroupoid (R := scalars) originalProgram :=
  ⟨model scalars, model scalars, PrimitiveModelMap.ofModelHom (nativeHorizontal a)⟩

private def sharedChange (a : ℤ) :
    SharedPrimitiveChange.ComparisonGroupoid originalProgram originalNames originalNames
      (kept (𝟙 index)) (keptRelations (𝟙 index)) (keptPartials (𝟙 index)) scalars originalData :=
  ⟨originalFixedModel, originalFixedModel, (primitiveRead _ _).symm (fixedHorizontal a)⟩

private theorem native_maps_ne : nativeMap scalars 0 3 ≠ nativeMap scalars 0 5 := by
  intro equal
  have values := congrArg (fun f : model scalars ⟶ model scalars =>
    (f.hom.val (some true)).hom (1 : ℤ)) equal
  change (3 : ℤ) * 1 = 5 * 1 at values
  norm_num at values

private theorem native_horizontal_ne : nativeHorizontal 3 ≠ nativeHorizontal 5 := by
  intro equal
  exact native_maps_ne ((cancel_mono nativeIdentification.hom).1 equal)

private theorem fixed_horizontal_ne : fixedHorizontal 3 ≠ fixedHorizontal 5 := by
  intro equal
  have same := (cancel_mono fixedIdentification.hom).1 equal
  exact native_maps_ne (congrArg (fun f : originalFixedModel ⟶ originalFixedModel => f.val) same)

/-- The actual specified primitive self-comparison commutes on every original
carrier, with identity on both independently retained endpoint models. -/
theorem primitive_identity_square :
    primitiveComparisonSquare originalProgram (primitiveChange 3) (primitiveChange 3)
      (Iso.refl _) (Iso.refl _) := by
  apply (primitiveComparisonSquare_iff originalProgram _ _ _ _).2
  let F := pullback originalProgram scalars
  let h := (PrimitiveModelMap.ofModelHom (i := originalProgram) (B := model scalars)
    (nativeHorizontal 3)).toModelHom
  change (𝟙 _) ≫ h = h ≫ F.map (𝟙 _)
  rw [Category.id_comp, F.map_id, Category.comp_id]

/-- Two admitted original specified changes admit no such primitive square
with the same identity pair, because the state actions differ. -/
theorem primitive_identity_square_rejected :
    ¬ primitiveComparisonSquare originalProgram (primitiveChange 3) (primitiveChange 5)
      (Iso.refl _) (Iso.refl _) := by
  intro comm
  have square := (primitiveComparisonSquare_iff originalProgram _ _ _ _).1 comm
  have equality : (𝟙 _) ≫ (PrimitiveModelMap.ofModelHom (i := originalProgram) (B := model scalars)
      (nativeHorizontal 5)).toModelHom =
      (PrimitiveModelMap.ofModelHom (i := originalProgram) (B := model scalars)
        (nativeHorizontal 3)).toModelHom ≫ (pullback originalProgram scalars).map (𝟙 _) := square
  apply native_horizontal_ne
  simpa only [PrimitiveModelMap.toModelHom_ofModelHom, Category.id_comp, Functor.map_id, Category.comp_id]
    using equality.symm

/-- The actual shared fixed-reduct carrier square holds for the original
specified map and both endpoint identities. -/
theorem shared_identity_square :
    SharedPrimitiveChange.carrierSquare originalProgram originalNames originalNames
      (kept (𝟙 index)) (keptRelations (𝟙 index)) (keptPartials (𝟙 index)) scalars originalData
      (sharedChange 3) (sharedChange 3) (Iso.refl _) (Iso.refl _) := by
  let e := SharedPrimitiveChange.comparisonHomEquiv originalProgram originalNames originalNames
    (kept (𝟙 index)) (keptRelations (𝟙 index)) (keptPartials (𝟙 index)) scalars originalData
    (sharedChange 3) (sharedChange 3)
  let comparison := e.symm (𝟙 (sharedChange 3))
  have left : comparison.sourceIso = Iso.refl _ := by apply Iso.ext; rfl
  have right : comparison.targetIso = Iso.refl _ := by apply Iso.ext; rfl
  simpa only [left, right] using comparison.comm

/-- Sharing the same actual fixed reduct does not identify the two distinct
specified state actions. The original identity pair fails the carrier square. -/
theorem shared_identity_square_rejected :
    ¬ SharedPrimitiveChange.carrierSquare originalProgram originalNames originalNames
      (kept (𝟙 index)) (keptRelations (𝟙 index)) (keptPartials (𝟙 index)) scalars originalData
      (sharedChange 3) (sharedChange 5) (Iso.refl _) (Iso.refl _) := by
  intro comm
  let e := SharedPrimitiveChange.comparisonHomEquiv originalProgram originalNames originalNames
    (kept (𝟙 index)) (keptRelations (𝟙 index)) (keptPartials (𝟙 index)) scalars originalData
    (sharedChange 3) (sharedChange 5)
  let comparison := e ⟨Iso.refl _, Iso.refl _, comm⟩
  have square := comparison.hom.iso.hom.w
  have equality : (𝟙 _) ≫ primitiveRead _ _ ((primitiveRead _ _).symm (fixedHorizontal 5)) =
      primitiveRead _ _ ((primitiveRead _ _).symm (fixedHorizontal 3)) ≫ sharedPullback.map (𝟙 _) :=
    square
  apply fixed_horizontal_ne
  simpa only [Equiv.apply_symm_apply, Category.id_comp, Functor.map_id, Category.comp_id] using equality.symm

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
