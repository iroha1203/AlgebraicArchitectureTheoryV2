import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPrimitiveBasicExamples

/-! # Lawful moving endpoints with independently incorrect fixed values

The original Law q(x)=f(x,zero) also holds for zero=1 and q(x)=x²+1.
Identity preserves these actual primitives, and all their degree bounds hold.
The prescribed fixed nullary value remains zero, so its residual has constant
coefficient one. This separates the fixed equations from Laws and preservation.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.MovingFixedMismatchExamples

open MvPolynomial ActualModelExamples MovingPrimitiveBasicExamples
  LinearPrimitiveBasicExamples BoundedPrimitiveBasicExamples

/-- Independent operations with the same mix and observation but a shifted nullary value. -/
def shiftedNatural : NaturalStructure ℤ signature (fun _ => 1) where
  total
    | .mix => natural.total .mix
    | .zero =>
      { app := fun _ _ _ _ _ => 1
        naturality := fun f _ _ => map_one f }
    | .observe => natural.total .observe
  quantity _ :=
    { app := fun _ _ _ x _ => x ⟨⟨SortName.state, .here⟩, 0⟩ ^ 2 + 1
      naturality := fun f x _ => by
        simp only [map_add, map_pow, map_one, Function.comp_apply] }

/-- The unchanged original written Law is proved on every coefficient algebra. -/
theorem shiftedNatural_laws (S : Type) [CommRing S] [Algebra ℤ S] :
    theory.Holds (shiftedNatural.toStructure S) := by
  intro name
  apply (Law.holds_equality_totalValue_iff quantityTerm mixAtZero _).2
  intro xs
  funext j
  rfl

/-- The shifted operations independently define an actual family of models. -/
def shiftedModel : NaturalModel ℤ theory (fun _ => 1) :=
  ⟨shiftedNatural, shiftedNatural_laws⟩

/-- Isolate the nullary coefficient before applying the chart's degree criterion. -/
private theorem zero_coefficient (j : Fin 1) :
    shiftedNatural.coefficients.total .zero j = 1 := rfl

/-- Read the independent shifted quantity without unfolding its full chart representation. -/
private theorem quantity_coefficient (q : signature.Quantity) (j : Fin 1) :
    shiftedNatural.coefficients.quantity q j = natural.coefficients.quantity q j + 1 := rfl

/-- The added constant respects every nonnegative primitive bound in this chart. -/
private theorem one_mem (ι : Type) (d : ℕ) :
    (1 : MvPolynomial ι ℤ) ∈ restrictTotalDegree ι ℤ d := by
  rw [mem_restrictTotalDegree, totalDegree_one]
  exact Nat.zero_le d

/-- The actual shifted model lies in the same quadratic coefficient chart. -/
theorem shiftedNatural_hasQuadraticBounds : shiftedNatural.HasDegreeBounds quadraticBounds := by
  constructor
  · intro f j
    cases f with
    | mix => exact natural_hasQuadraticBounds.1 .mix j
    | zero =>
      rw [zero_coefficient]
      exact one_mem _ _
    | observe => exact natural_hasQuadraticBounds.1 .observe j
  · intro q j
    rw [quantity_coefficient]
    exact Submodule.add_mem _ (natural_hasQuadraticBounds.2 q j) (one_mem _ _)

/-- Identity preserves this independent model before any fixed-data equation is imposed. -/
theorem shiftedModel_identity_preserves :
    StructureLinearPreservesAll (Interpretation.identity theory)
      shiftedNatural shiftedNatural (identityLinearStateFamily ℤ (fun _ => 1)) :=
  (structureLinearPreservesAll_models_iff (Interpretation.identity theory)
    shiftedModel shiftedModel _).2 (identityLinearStateFamily_preserves ℤ shiftedModel)

/-- The actual extracted full array of shifted primitives supplies both endpoints. -/
def shiftedCoefficients : BoundedPrimitiveCoefficientIndex (fun _ => 1) quadraticBounds → ℤ :=
  (boundedPrimitivePolynomialEquiv quadraticBounds).symm
    ⟨shiftedNatural, shiftedNatural_hasQuadraticBounds⟩

/-- The chart recovers the whole independent natural structure. -/
theorem shiftedCoefficients_recovers :
    (boundedPrimitivePolynomialEquiv quadraticBounds shiftedCoefficients).val = shiftedNatural :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv quadraticBounds).apply_symm_apply
    ⟨shiftedNatural, shiftedNatural_hasQuadraticBounds⟩)

/-- This is a genuine free moving point with two Lawful, bounded endpoints and fixed matrices. -/
def shiftedRawPoint : MovingRawPoint quadraticBounds quadraticBounds fixedData ℤ :=
  ⟨shiftedCoefficients, shiftedCoefficients, identityChange.val.matrices, identity_fixed⟩

/-- The free point's actual natural linear family preserves its independent endpoints. -/
theorem shiftedRawPoint_preserves : StructureLinearPreservesAll (Interpretation.identity theory)
    shiftedNatural shiftedNatural shiftedRawPoint.2.2.val.toNatural := by
  change StructureLinearPreservesAll _ _ _ identityChange.val.matrices.toNatural
  rw [NaturalLinearStateFamily.toNatural_matrices]
  exact shiftedModel_identity_preserves

/-- The actual fixed nullary residual is the constant polynomial one. -/
theorem shifted_fixed_residual :
    fixedTotalResidual fixedData.sourceNames.val fixedData.sourceRanks
      shiftedNatural fixedData.data () 0 = 1 := by
  change (1 : MvPolynomial (InputCoordinate (fun _ : fixedSignature.SortType => 1)
    (fixedSignature.totalArity ()).inputs) ℤ) - 0 = 1
  exact sub_zero _

/-- A concrete nonzero monomial witnesses failure of the prescribed fixed value. -/
theorem shifted_fixed_constant_coefficient :
    coeff 0 (fixedTotalResidual fixedData.sourceNames.val fixedData.sourceRanks
      shiftedNatural fixedData.data () 0) = 1 := by
  classical
  rw [shifted_fixed_residual, coeff_one]
  exact if_pos rfl

/-- Laws and actual identity preservation do not imply the independent fixed equations. -/
theorem shifted_not_fixed : ¬ FixedPolynomialReduct fixedData.sourceNames.val
    fixedData.sourceRanks shiftedNatural fixedData.data := by
  intro h
  have zero := h.1 () 0 0
  rw [shifted_fixed_constant_coefficient] at zero
  exact one_ne_zero zero

/-- An actual reduct equality identifies its entire dependent total-operation family. -/
private theorem total_heq {sig : Signature} {A B : Structure sig} (h : A = B) :
    HEq A.total B.total := by
  cases h
  rfl

/-- The fixed reduct already differs from the prescribed data at the integer algebra. -/
theorem shifted_actual_reduct_ne :
    fixedData.sourceNames.val.restrict (shiftedModel.evaluate ℤ).obj ≠
      fixedData.data.toStructure ℤ := by
  intro same
  have same_total : HEq
      (fixedData.sourceNames.val.restrict (shiftedModel.evaluate ℤ).obj).total
      (fixedData.data.toStructure ℤ).total := total_heq same
  have ops := eq_of_heq same_total
  have point := congrArg (fun op => op () Assignment.empty 0) ops
  exact (by decide : (1 : ℤ) ≠ 0) point

end SHIGURE.PolynomialRealizations.MovingFixedMismatchExamples
