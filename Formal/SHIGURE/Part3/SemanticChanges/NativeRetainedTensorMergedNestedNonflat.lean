import Formal.SHIGURE.Part3.SemanticChanges.NativeRetainedTensorMergedChosenContexts
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedCoefficientState
import Formal.SHIGURE.Part3.SemanticChanges.NativeRetainedTensorNonflatObservationExample

/-! # Apply the original nested coefficient/context cells to the original merged-sort map -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample.Indexed

open CategoryTheory Opposite TensorRealization

/-- Use the rational ground algebra for the original merged state before coefficient transport in
Theorem 7.6. -/
private abbrev rationals : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ
/-- Take the polynomial algebra over the rationals as the intermediate coefficient object before
specialization in Theorem 7.6. -/
private abbrev polynomials : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (Polynomial ℚ)
/-- Form the primitive theory of the shared value names to restrict the fixed source map in
Construction 7.5. -/
private abbrev sharedTheory :=
  sharedPrimitiveTheory (P := theory) (K := valueSignature) valueNames

/-- Read the merged fixed map over the rationals in the full context, keeping both reads for
subsequent restriction in Theorem 7.6. -/
private noncomputable def fullH :=
  (RetainedPointwise.retainedFixedModels (K := sharedTheory) (P := theory)
    valueNames fullContext rationals valueData).map mergingFixedMap

/-- Extend the prescribed value structure to polynomial coefficients for the upper row in Theorem
7.6. -/
private noncomputable abbrev polynomialDatum := (fixedDataChange polynomialCoefficients).obj valueData

/-- Apply the upper context's coefficient functor to the full merged map to obtain the state tested
by the mixed square of Theorem 7.6. -/
private noncomputable def polynomialH :=
  (FixedRetained.coefficientAt identifications upper names polynomialCoefficients valueData point).map fullH

/-- The fixed state is precisely the native scalar extension of the original
merged-sort state after reading it in the full source context. -/
theorem polynomialH_original :
    polynomialH.val =
      (coefficientChange fullContext.selected polynomialCoefficients).map
        ((modelPullback fullContext.inclusion rationals).map mergingNative) := by
  calc
    _ = (coefficientChange fullContext.selected polynomialCoefficients).map fullH.val :=
      FixedRetained.coefficientAt_map identifications upper names polynomialCoefficients valueData point fullH
    _ = _ := congrArg (fun f => (coefficientChange fullContext.selected polynomialCoefficients).map f)
      (RetainedPointwise.retainedFixedModels_map (K := sharedTheory) (P := theory)
        valueNames fullContext rationals valueData mergingFixedMap)

/-- Use the supported upper family with its polynomial datum to place the merged state in the total
category of Setup 7.1. -/
private noncomputable abbrev polynomialRows :=
  FixedRetained.rows identifications upper names (@kept) (@trees upper) polynomials polynomialDatum

/-- The original higher change is the same merged-sort map into its original
pullback target, placed over the identity of the single source-theory index. -/
noncomputable def originalPolynomialTotalH :=
  NativeFixedReduct.verticalArrow polynomialRows point polynomialH

/-- For any contravariant Cat row, cancel the identity comparison of Setup 7.1 to recover the state
of a vertical total arrow. -/
private theorem vertical_state {I : Type*} [Category I] (F : Iᵒᵖ ⥤ Cat)
    (i : I) {A B : F.obj (op i)} (h : A ⟶ B) :
    (NativeFixedReduct.verticalArrow F i h).fiber ≫
      (F.toPseudoFunctor'.mapId (.mk (op i))).hom.toNatTrans.app B = h := by
  change (h ≫ (F.toPseudoFunctor'.mapId (.mk (op i))).inv.toNatTrans.app B) ≫
    (F.toPseudoFunctor'.mapId (.mk (op i))).hom.toNatTrans.app B = h
  rw [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
  exact @Category.comp_id (F.obj (op i)) (inferInstance : Category (F.obj (op i))) A B h

/-- Removing the original theory unit recovers the actual fixed horizontal
state, here regarded as an arrow into the original merged model's pullback. -/
theorem originalPolynomialTotalH_state :
    type_of% (vertical_state polynomialRows point polynomialH) :=
  vertical_state polynomialRows point polynomialH

/-- The universal two-cell pasting specializes to the actual original H,
the proper retained read, and nonflat specialization of the coefficient to zero. -/
theorem originalPolynomialTotalH_chi_paste :
    type_of% (FixedRetained.nestedContextCoefficient_chi_paste identifications inside names (@kept)
      (@trees lower) (@trees upper) specializeAtZero polynomialDatum originalPolynomialTotalH) :=
  FixedRetained.nestedContextCoefficient_chi_paste identifications inside names (@kept)
    (@trees lower) (@trees upper) specializeAtZero polynomialDatum originalPolynomialTotalH

end SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample.Indexed
