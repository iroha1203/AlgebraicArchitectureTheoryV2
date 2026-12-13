import Formal.SHIGURE.Part3.SemanticChanges.NativeRetainedTensorMergedObservationExample
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Nonflat coefficient evaluation of the original proper retained Tensor change -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample

open CategoryTheory TensorRealization

/-- Choose the rational algebra as the starting point and the target of specialization for the
coefficient square of Theorem 7.6. -/
private abbrev rationals : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ
/-- Use the rational polynomial algebra to exhibit a regular variable killed by specialization in
the example of Theorem 7.6. -/
private abbrev polynomials : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (Polynomial ℚ)

/-- Extend the original rational model to the polynomial coefficient algebra. -/
def polynomialCoefficients : rationals ⟶ polynomials :=
  CommAlgCat.ofHom (Algebra.ofId ℚ (Polynomial ℚ))

/-- Setting 7.1 nonflat example. Evaluation at zero over the rationals supplies the specialization
used to test observation preservation after restriction. -/
def specializeAtZero : polynomials ⟶ rationals :=
  CommAlgCat.ofHom (Polynomial.aeval (R := ℚ) (0 : ℚ))

/-- The specialization is nonflat: the regular polynomial variable kills the nonzero unit. -/
theorem specializeAtZero_not_flat :
    letI : Algebra (Polynomial ℚ) ℚ := specializeAtZero.hom.toRingHom.toAlgebra
    ¬ Module.Flat (Polynomial ℚ) ℚ := by
  letI : Algebra (Polynomial ℚ) ℚ := specializeAtZero.hom.toRingHom.toAlgebra
  intro flat
  letI := flat
  have regular : IsRegular (Polynomial.X : Polynomial ℚ) :=
    IsRegular.of_ne_zero Polynomial.X_ne_zero
  have injective := Module.Flat.isSMulRegular_of_isRegular (M := ℚ) regular
  have same : (Polynomial.X : Polynomial ℚ) • (1 : ℚ) = (Polynomial.X : Polynomial ℚ) • (0 : ℚ) := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_zero]
    exact Polynomial.aeval_X (R := ℚ) (0 : ℚ)
  exact one_ne_zero (injective same)

/-- Keep the designated source read and discard the zero read to test proper context restriction in
Theorem 7.6. -/
private abbrev retained := OneReadContext.context theory true
/-- Use the value signature's primitive theory to specify the common fixed vocabulary of
Construction 7.5 before scalar extension. -/
private abbrev sharedTheory : Presentation ℚ :=
  sharedPrimitiveTheory (P := theory) (K := valueSignature) valueNames
/-- Restrict the value names to the chosen read context so both scalar changes in Theorem 7.6 use
the same fixed vocabulary. -/
private abbrev retainedNames :=
  RetainedPointwise.retainedNames (K := sharedTheory) (P := theory) valueNames retained
/-- Restrict the original rational value data before extending scalars in the observation example of
Theorem 7.6. -/
private abbrev retainedDatum :=
  RetainedPointwise.retainedData (K := sharedTheory) (P := theory) valueNames retained rationals valueData

/-- The selected context is proper because it discards the original second read. -/
theorem retained_nonflat_context_proper : Declaration.total false ∉ retained.kept :=
  merged_retains_only_designated_read.1

/-- Paste the native coefficient squares for polynomial extension and evaluation at zero to compare
the two orders of restriction in Theorem 7.6. -/
private theorem retained_coefficient_orders :
    (modelPullback retained.inclusion rationals ⋙
      coefficientChange retained.selected polynomialCoefficients) ⋙
        coefficientChange retained.selected specializeAtZero =
      (coefficientChange theory polynomialCoefficients ⋙
        coefficientChange theory specializeAtZero) ⋙ modelPullback retained.inclusion rationals := by
  rw [model_coefficient_square retained.inclusion polynomialCoefficients, Functor.assoc,
    model_coefficient_square retained.inclusion specializeAtZero, ← Functor.assoc]

/-- Both coefficient/context orders give the same whole native state for the
actual original merged-sort change. -/
theorem retained_nonflat_native_H :
    type_of% (Functor.hcongr_hom retained_coefficient_orders mergingNative) :=
  Functor.hcongr_hom retained_coefficient_orders mergingNative

/-- Apply the supported read restriction to the original fixed merged map for the coefficient test
of Theorem 7.6. -/
private noncomputable def retainedH :=
  (RetainedPointwise.retainedFixedModels (K := sharedTheory) (P := theory)
    valueNames retained rationals valueData).map mergingFixedMap

/-- Change the retained rational datum to polynomial coefficients to supply the fixed input for
specialization in Theorem 7.6. -/
private noncomputable abbrev polynomialDatum :=
  (fixedDataChange polynomialCoefficients).obj retainedDatum

/-- Extend the retained fixed map to the polynomial algebra before testing observation preservation
under specialization in Theorem 7.6. -/
private noncomputable def polynomialH :=
  (fixedCoefficientChange (P := retained.selected) retainedNames polynomialCoefficients retainedDatum).map
    retainedH

/-- Apply the nonflat specialization to the original whole retained change. -/
noncomputable def retainedSpecializedH :=
  (fixedCoefficientChange (P := retained.selected) retainedNames specializeAtZero polynomialDatum).map
    polynomialH

/-- Use the selected context's retention of the result sort to name the shared output in
Construction 7.5 after specialization. -/
private abbrev retainedValueSort :
    (RetainedPointwise.retainedContext (K := sharedTheory) (P := theory) valueNames retained).selected.signature.SortType :=
  ⟨(), OneReadContext.retainsSort (P := theory) true false⟩

/-- Identify the selected total operation's output with the retained fixed sort to apply the
observation equation of Construction 7.5. -/
private theorem outputRetained :
    (retained.selected.signature.totalArity PUnit.unit).output = retainedNames.val.onSort retainedValueSort := by
  symm
  change retained.names.val.onSort (retainedNames.val.onSort retainedValueSort) = false
  unfold retainedNames RetainedPointwise.retainedNames
  simp only [Context.namesOfLE_sort]
  rfl

/-- After nonflat specialization the same whole retained arrow preserves its
original selected coordinate read for every input in the changed model. -/
theorem retained_nonflat_original_read :
    type_of% (fixedObservationRead_map (P := retained.selected) retainedNames rationals
      retainedSpecializedH PUnit.unit (r := retainedValueSort) outputRetained) :=
  fixedObservationRead_map (P := retained.selected) retainedNames rationals
    retainedSpecializedH PUnit.unit (r := retainedValueSort) outputRetained

end SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample
