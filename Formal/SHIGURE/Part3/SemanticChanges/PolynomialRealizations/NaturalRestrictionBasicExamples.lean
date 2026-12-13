import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalSignatureRestriction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualModelExamples
import Formal.SHIGURE.Part1.FixedModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedPolynomialReducts

/-! # A genuine closed fixed reduct of the nonlinear model

The parameter carrier and its nullary zero are a closed subsignature. The
actual x²+p model has this reduct with constant zero on every algebra, but
not with constant one over the integers. The original model Law is retained.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.NaturalRestrictionBasicExamples

open ActualModelExamples

/-- The fixed signature contains the parameter carrier and its nullary constant. -/
def parameterSignature : Signature.{0} where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[], ()⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The fixed parameter signature for Theorem 7.8 has no relations, so its reduct needs only the
carrier and its constant. -/
instance : IsEmpty parameterSignature.Rel := ⟨fun r => nomatch r⟩
/-- The parameter constant is total and the signature declares no partial operations, as required
for the polynomial reduct in Theorem 7.8. -/
instance : IsEmpty parameterSignature.Partial := ⟨fun p => nomatch p⟩

/-- Inclusion is closed under all input and output sorts, by its actual arity equality. -/
def parameterNames : Subsignature parameterSignature signature :=
  ⟨{ onSort := fun _ => .parameter
     onTotal := fun _ => .zero
     onRel := fun r => nomatch r
     onPartial := fun p => nomatch p
     onQuantity := fun q => nomatch q
     totalArity _ := rfl
     relInputs r := nomatch r
     partialArity p := nomatch p
     quantityArity q := nomatch q },
    ⟨(fun x y _ => by cases x; cases y; rfl), (fun x y _ => by cases x; cases y; rfl),
      (fun r _ _ => nomatch r), (fun p _ _ => nomatch p), (fun q _ _ => nomatch q)⟩⟩

/-- Independently specified natural fixed data, before any comparison with a reduct. -/
def fixedNatural (c : ℤ) : NaturalStructure ℤ parameterSignature (fun _ => 1) where
  total _ :=
    { app := fun U _ _ _ _ => algebraMap ℤ U c
      naturality := fun φ _ _ => φ.commutes c }
  quantity q := nomatch q

/-- The actual natural reduct agrees with independent zero data on every coefficient algebra. -/
theorem restrict_natural_eq_zero :
    natural.restrict parameterNames.val = fixedNatural 0 := by
  apply NaturalStructure.ext
  · funext f
    apply ConstrainedChanges.PolynomialNaturalMaps.NaturalMap.ext
    intro U inst alg
    funext x j
    change (0 : U) = algebraMap ℤ U 0
    exact (map_zero _).symm
  · funext q
    exact nomatch q

/-- The original actual model has precisely the prescribed fixed reduct. -/
theorem actual_fixed_reduct (U : Type) [CommRing U] [Algebra ℤ U] :
    parameterNames.val.restrict (model.evaluate U).obj = (fixedNatural 0).toStructure U := by
  change parameterNames.val.restrict (natural.toStructure U) = _
  rw [← NaturalStructure.toStructure_restrict, restrict_natural_eq_zero]

/-- The positive case reaches the existing Part I fixed-data model type. -/
def actualFixedModel (U : Type) [CommRing U] [Algebra ℤ U] :
    FixedModel theory parameterNames ((fixedNatural 0).toStructure U) :=
  ⟨model.evaluate U, actual_fixed_reduct U⟩

/-- The fixed-model construction retains the original model and all its Laws. -/
theorem actualFixedModel_model (U : Type) [CommRing U] [Algebra ℤ U] :
    (actualFixedModel U).model = model.evaluate U := rfl

/-- Equality of structures identifies their dependent total operations, letting the fixed constant
distinguish two candidate reducts in Theorem 7.8. -/
private theorem total_heq {sig : Signature} {A B : Structure sig} (h : A = B) :
    HEq A.total B.total := by
  cases h
  rfl

/-- Constant one is not the actual fixed reduct, already at the integer algebra. -/
theorem actual_reduct_ne_one :
    parameterNames.val.restrict (model.evaluate ℤ).obj ≠ (fixedNatural 1).toStructure ℤ := by
  intro same
  have same_total : HEq (parameterNames.val.restrict (model.evaluate ℤ).obj).total
      ((fixedNatural 1).toStructure ℤ).total := total_heq same
  have ops := eq_of_heq same_total
  have point := congrArg (fun op => op () Assignment.empty 0) ops
  exact (by decide : (0 : ℤ) ≠ 1) point

/-- All-algebra fixedness cannot be replaced by an independently chosen wrong constant. -/
theorem not_all_actual_reduct_one :
    ¬ ∀ (U : Type) [CommRing U] [Algebra ℤ U],
      parameterNames.val.restrict (model.evaluate U).obj = (fixedNatural 1).toStructure U := by
  intro same
  exact actual_reduct_ne_one (same ℤ)

/-- The fixed parameter rank is the prescribed ambient parameter rank. -/
def fixedRanks : ∀ s : parameterSignature.SortType,
    (fun _ : SortName => 1) (parameterNames.val.onSort s) =
      (fun _ : parameterSignature.SortType => 1) s := fun _ => rfl

/-- The real fixed-coefficient predicate has an independent positive instance. -/
theorem fixed_zero :
    FixedPolynomialReduct parameterNames.val fixedRanks natural (fixedNatural 0) :=
  (fixedPolynomialReduct_iff_actual_reduct parameterNames.val fixedRanks natural
    (fixedNatural 0)).2 (fun U _ _ => actual_fixed_reduct U)

/-- The same predicate rejects independently prescribed constant-one data. -/
theorem not_fixed_one :
    ¬ FixedPolynomialReduct parameterNames.val fixedRanks natural (fixedNatural 1) := by
  intro fixed
  exact not_all_actual_reduct_one
    ((fixedPolynomialReduct_iff_actual_reduct parameterNames.val fixedRanks natural
      (fixedNatural 1)).1 fixed)

/-- The original nullary mismatch gives the actual nonzero constant coefficient minus one. -/
theorem fixedResidual_constant_coefficient :
    MvPolynomial.coeff 0 (fixedTotalResidual parameterNames.val fixedRanks natural
      (fixedNatural 1) () 0) = (-1 : ℤ) := by
  classical
  have normalized := (fixedPolynomialReduct_iff_natural parameterNames.val fixedRanks natural
    (fixedNatural 0)).1 fixed_zero
  rw [fixedTotalResidual, normalized]
  let P := MvPolynomial (InputCoordinate (sig := parameterSignature) (fun _ => 1) []) ℤ
  have zero : (fixedNatural 0).coefficients.total () 0 = 0 := by
    change algebraMap ℤ P 0 = 0
    exact map_zero _
  have one : (fixedNatural 1).coefficients.total () 0 = 1 := by
    change algebraMap ℤ P 1 = 1
    exact map_one _
  rw [zero, one]
  simp only [zero_sub, MvPolynomial.coeff_neg, MvPolynomial.coeff_one, ite_true]

end SHIGURE.PolynomialRealizations.NaturalRestrictionBasicExamples
