import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricFreeNaturalMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricQuadraticExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearChangeExamples
import Formal.SHIGURE.Part2.Descent.Operations
import Mathlib.Algebra.Algebra.Prod

/-! # Intrinsic quadratic coefficients on quotient rings and a split cover

Implementation notes: the three coefficients are actual output tensors with
pure symmetric powers of the input dual. The independent natural-map
equivalence is only applied after these tensors have been constructed.
The split cover is the diagonal algebra `R → R × R`, with its genuine
double-linear standard overlap. Recovery uses the inverse of Part II's
fixed-vector equivalence, rather than naming scalar extension itself descent.
The nonlinear primitive is the original square; its accompanying linear
primitive change is zero. This is one coefficient-and-change example, not
effective descent of the whole category of polynomial changes.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.SymmetricCoefficientSplitExamples

open scoped Classical TensorProduct
open ConstrainedChanges.PolynomialNaturalMaps CoefficientDescent

/-- The rank-one coordinate type is universe-compatible with its coefficient ring. -/
abbrev One := ULift.{u} Unit

/-- The single input and output coordinate of the representative. -/
def coordinate : One.{u} := ⟨()⟩

variable (R : Type u) [CommRing R]

/-- The original intrinsic coefficient module, including all three degrees. -/
abbrev Coefficients := SymmetricCoefficientModule R (One.{u} → R) (One.{u} → R) 2

/-- A single coefficient is an actual output tensor and pure symmetric dual tensor. -/
def quadraticTerm (n : Fin 3) (a : R) : Coefficients R :=
  boundedSymmetricGenerator R One One 2 n (fun _ => a)
    (fun _ => finiteFreeDualBasis R One coordinate)

/-- The intrinsic representative of `a₀ + a₁ x + a₂ x²`. -/
def quadraticCoefficients (a₀ a₁ a₂ : R) : Coefficients R :=
  quadraticTerm R 0 a₀ + quadraticTerm R 1 a₁ + quadraticTerm R 2 a₂

/-- The actual symmetric tensor reads as its original coordinate monomial. -/
theorem quadraticTerm_polynomial (n : Fin 3) (a : R) :
    (symmetricCoefficientPolynomialEquiv R One One 2 (quadraticTerm R n a) coordinate :
      MvPolynomial One R) = MvPolynomial.C a * MvPolynomial.X coordinate ^ n.val :=
  symmetricCoefficientPolynomialEquiv_coordinate_power R One One 2 n
    (fun _ => a) coordinate coordinate

/-- The three actual tensor coefficients have the advertised formal polynomial. -/
theorem quadraticCoefficients_polynomial (a₀ a₁ a₂ : R) :
    (symmetricCoefficientPolynomialEquiv R One One 2
      (quadraticCoefficients R a₀ a₁ a₂) coordinate : MvPolynomial One R) =
      MvPolynomial.C a₀ + MvPolynomial.C a₁ * MvPolynomial.X coordinate +
        MvPolynomial.C a₂ * MvPolynomial.X coordinate ^ 2 := by
  simp only [quadraticCoefficients, map_add, Pi.add_apply, Submodule.coe_add]
  rw [quadraticTerm_polynomial, quadraticTerm_polynomial, quadraticTerm_polynomial]
  change MvPolynomial.C a₀ * MvPolynomial.X coordinate ^ 0 +
      MvPolynomial.C a₁ * MvPolynomial.X coordinate ^ 1 +
      MvPolynomial.C a₂ * MvPolynomial.X coordinate ^ 2 = _
  rw [pow_zero, pow_one, mul_one]

/-- Every algebra evaluates the intrinsic coefficients through the existing independent natural map. -/
theorem quadraticCoefficients_natural (a₀ a₁ a₂ : R)
    (S : Type u) [CommRing S] [Algebra R S] (x : S) :
    (symmetricCoefficientNaturalEquiv R One One 2
      (quadraticCoefficients R a₀ a₁ a₂)).val.app S (fun _ => x) coordinate =
      algebraMap R S a₀ + algebraMap R S a₁ * x + algebraMap R S a₂ * x ^ 2 := by
  rw [symmetricCoefficientNaturalEquiv_app, quadraticCoefficients_polynomial]
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]

/-- The inverse classification recovers the whole original intrinsic coefficient. -/
theorem quadraticCoefficients_roundtrip (a₀ a₁ a₂ : R) :
    (symmetricCoefficientNaturalEquiv R One One 2).symm
      (symmetricCoefficientNaturalEquiv R One One 2
        (quadraticCoefficients R a₀ a₁ a₂)) = quadraticCoefficients R a₀ a₁ a₂ :=
  symmetricCoefficientNaturalEquiv_symm_apply_apply R One One 2 _

/-- Arbitrary coefficient transport preserves the formal polynomial of the actual tensors. -/
theorem quadraticCoefficients_map {T : Type u} [CommRing T] (f : R →+* T)
    (a₀ a₁ a₂ : R) :
    MvPolynomial.map f
      (symmetricCoefficientPolynomialEquiv R One One 2
        (quadraticCoefficients R a₀ a₁ a₂) coordinate : MvPolynomial One R) =
      (symmetricCoefficientPolynomialEquiv T One One 2
        (quadraticCoefficients T (f a₀) (f a₁) (f a₂)) coordinate : MvPolynomial One T) := by
  rw [quadraticCoefficients_polynomial, quadraticCoefficients_polynomial]
  simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]

/-- A quotient by any ideal retains the same generic coefficient polynomial, without flatness. -/
theorem quadraticCoefficients_quotient (I : Ideal R) (a₀ a₁ a₂ : R) :
    MvPolynomial.map (Ideal.Quotient.mk I)
      (symmetricCoefficientPolynomialEquiv R One One 2
        (quadraticCoefficients R a₀ a₁ a₂) coordinate : MvPolynomial One R) =
      (symmetricCoefficientPolynomialEquiv (R ⧸ I) One One 2
        (quadraticCoefficients (R ⧸ I) (Ideal.Quotient.mk I a₀)
          (Ideal.Quotient.mk I a₁) (Ideal.Quotient.mk I a₂)) coordinate :
            MvPolynomial One (R ⧸ I)) :=
  quadraticCoefficients_map R (Ideal.Quotient.mk I) a₀ a₁ a₂

/-- Quotient evaluation commutes with the original full quadratic natural map. -/
theorem quadraticCoefficients_quotient_evaluate (I : Ideal R) (a₀ a₁ a₂ x : R) :
    (symmetricCoefficientNaturalEquiv (R ⧸ I) One One 2
      (quadraticCoefficients (R ⧸ I) (Ideal.Quotient.mk I a₀)
        (Ideal.Quotient.mk I a₁) (Ideal.Quotient.mk I a₂))).val.app (R ⧸ I)
          (fun _ => Ideal.Quotient.mk I x) coordinate =
      Ideal.Quotient.mk I ((symmetricCoefficientNaturalEquiv R One One 2
        (quadraticCoefficients R a₀ a₁ a₂)).val.app R (fun _ => x) coordinate) := by
  rw [quadraticCoefficients_natural, quadraticCoefficients_natural]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, map_add, map_mul, map_pow]

/-- The genuine two-component diagonal algebra is faithfully flat, including over the zero ring. -/
theorem split_faithfullyFlat : Module.FaithfullyFlat R (R × R) :=
  Module.FaithfullyFlat.of_linearEquiv R (Fin 2 →₀ R)
    ((LinearEquiv.finTwoArrow R R).symm.trans
      (Finsupp.linearEquivFunOnFinite R R (Fin 2)).symm)

attribute [local instance] split_faithfullyFlat

/-- The actual standard descent datum of the intrinsic coefficient module on the split cover. -/
def splitCoefficientDatum : Datum R (R × R) ((R × R) ⊗[R] Coefficients R) :=
  standardDatum

/-- The local coefficient section is a fixed vector of the genuine overlap. -/
def splitCoefficientSection (a₀ a₁ a₂ : R) :
    (splitCoefficientDatum R).toCoaction.descended :=
  standardUnit (A := R) (B := R × R) (quadraticCoefficients R a₀ a₁ a₂)

/-- The section retains the actual scalar-extended intrinsic tensor coefficient. -/
theorem splitCoefficientSection_val (a₀ a₁ a₂ : R) :
    (splitCoefficientSection R a₀ a₁ a₂).val =
      (1 : R × R) ⊗ₜ[R] quadraticCoefficients R a₀ a₁ a₂ := rfl

/-- The two distinct coefficient positions remain visible in the split overlap. -/
theorem splitCoefficient_overlap (a₀ a₁ a₂ : R) :
    (splitCoefficientDatum R).overlap
      ((((1, 0) : R × R) ⊗ₜ[R] quadraticCoefficients R a₀ a₁ a₂) ⊗ₜ[R] ((0, 1) : R × R)) =
      ((1, 0) : R × R) ⊗ₜ[R] (((0, 1) : R × R) ⊗ₜ[R]
        quadraticCoefficients R a₀ a₁ a₂) :=
  standardOverlap_tmul _ _ _

/-- The same section is an actual compatible chosen element in Part II's descent API. -/
def splitChosenCoefficient (a₀ a₁ a₂ : R) :=
  (elementEquiv (splitCoefficientDatum R)).symm (splitCoefficientSection R a₀ a₁ a₂)

/-- Effective descent uses the actual inverse equalizer comparison on compatible chosen elements. -/
def recoverSplitCoefficient
    (c : {c : (R × R) ⊗[R] Coefficients R //
      (unitDatum R (R × R)).Compatible (splitCoefficientDatum R)
        (LinearMap.toSpanSingleton (R × R) ((R × R) ⊗[R] Coefficients R) c)}) :
    Coefficients R :=
  (standardUnitEquiv (A := R) (B := R × R) (M := Coefficients R)).symm
    (elementEquiv (splitCoefficientDatum R) c)

/-- The actual compatible local coefficient descends back to the original intrinsic coefficient. -/
theorem splitCoefficient_recovers (a₀ a₁ a₂ : R) :
    recoverSplitCoefficient R (splitChosenCoefficient R a₀ a₁ a₂) =
      quadraticCoefficients R a₀ a₁ a₂ := by
  unfold recoverSplitCoefficient splitChosenCoefficient
  rw [Equiv.apply_symm_apply]
  exact (standardUnitEquiv (A := R) (B := R × R) (M := Coefficients R)).symm_apply_apply _

/-- Re-extending the recovered coefficient returns every compatible original local tensor section. -/
theorem recoverSplitCoefficient_extends
    (c : {c : (R × R) ⊗[R] Coefficients R //
      (unitDatum R (R × R)).Compatible (splitCoefficientDatum R)
        (LinearMap.toSpanSingleton (R × R) ((R × R) ⊗[R] Coefficients R) c)}) :
    (1 : R × R) ⊗ₜ[R] recoverSplitCoefficient R c = c.val := by
  have h := (standardUnitEquiv (A := R) (B := R × R) (M := Coefficients R)).apply_symm_apply
    (elementEquiv (splitCoefficientDatum R) c)
  exact congrArg Subtype.val h

/-- Recovery retains the independent bounded natural map on all coefficient algebras. -/
theorem splitCoefficient_natural_recovers (a₀ a₁ a₂ : R) :
    symmetricCoefficientNaturalEquiv R One One 2
      (recoverSplitCoefficient R (splitChosenCoefficient R a₀ a₁ a₂)) =
      symmetricCoefficientNaturalEquiv R One One 2 (quadraticCoefficients R a₀ a₁ a₂) := by
  rw [splitCoefficient_recovers]

/-- Native intrinsic coefficients over the product algebra have the same mapped generic polynomial. -/
theorem splitCoefficient_local_polynomial (a₀ a₁ a₂ : R) :
    MvPolynomial.map (algebraMap R (R × R))
      (symmetricCoefficientPolynomialEquiv R One One 2
        (quadraticCoefficients R a₀ a₁ a₂) coordinate : MvPolynomial One R) =
      (symmetricCoefficientPolynomialEquiv (R × R) One One 2
        (quadraticCoefficients (R × R) (algebraMap R (R × R) a₀)
          (algebraMap R (R × R) a₁) (algebraMap R (R × R) a₂)) coordinate :
            MvPolynomial One (R × R)) :=
  quadraticCoefficients_map R (algebraMap R (R × R)) a₀ a₁ a₂

/-- The local square uses the actual intrinsic product-algebra coefficient at every algebra point. -/
theorem splitCoefficient_local_square (S : Type u) [CommRing S] [Algebra (R × R) S] (x : S) :
    (symmetricCoefficientNaturalEquiv (R × R) One One 2
      (quadraticCoefficients (R × R) 0 0 1)).val.app S (fun _ => x) coordinate = x ^ 2 := by
  rw [quadraticCoefficients_natural]
  simp only [map_zero, map_one, zero_mul, zero_add, one_mul]

/-- The accompanying local linear change is the zero endomorphism of the actual extended state module. -/
def splitLocalH : ((R × R) ⊗[R] R) →ₗ[R × R] ((R × R) ⊗[R] R) := 0

/-- This local linear change satisfies the genuine double-overlap compatibility condition. -/
theorem splitLocalH_compatible :
    (standardDatum (A := R) (B := R × R) (M := R)).Compatible
      (standardDatum (A := R) (B := R × R) (M := R)) (splitLocalH R) := by
  apply (Datum.compatible_iff_coaction _ _ _).2
  intro x
  simp [splitLocalH]

/-- Descend the actual compatible local linear map and identify its fixed state module with the original one. -/
def splitRecoveredH : R →ₗ[R] R :=
  (standardUnitEquiv (A := R) (B := R × R) (M := R)).symm.toLinearMap.comp
    (((standardDatum (A := R) (B := R × R) (M := R)).descendMap
      (standardDatum (A := R) (B := R × R) (M := R))
        (splitLocalH R) (splitLocalH_compatible R)).comp
          (standardUnitEquiv (A := R) (B := R × R) (M := R)).toLinearMap)

/-- The descended linear change is the original zero map, with its actual inverse comparison used. -/
theorem splitRecoveredH_eq_zero : splitRecoveredH R = 0 := by
  apply LinearMap.ext
  intro x
  change (standardUnitEquiv (A := R) (B := R × R) (M := R)).symm
    ((standardDatum (A := R) (B := R × R) (M := R)).descendMap
      (standardDatum (A := R) (B := R × R) (M := R))
        (splitLocalH R) (splitLocalH_compatible R)
          (standardUnitEquiv (A := R) (B := R × R) (M := R) x)) = 0
  have hz : (standardDatum (A := R) (B := R × R) (M := R)).descendMap
      (standardDatum (A := R) (B := R × R) (M := R))
        (splitLocalH R) (splitLocalH_compatible R)
          (standardUnitEquiv (A := R) (B := R × R) (M := R) x) = 0 := by
    apply Subtype.ext
    rfl
  rw [hz, map_zero]

/-- Under the actual tensor-unit comparison, the local linear change is zero on the product carrier. -/
theorem splitLocalH_carrier (x : R × R) :
    TensorProduct.AlgebraTensorModule.rid R (R × R) (R × R)
      (splitLocalH R ((TensorProduct.AlgebraTensorModule.rid R (R × R) (R × R)).symm x)) = 0 := by
  simp only [splitLocalH, LinearMap.zero_apply, map_zero]

/-- Evaluate an actual intrinsic coefficient at the rank-one integer point one. -/
private def squareCoefficientReadout : Coefficients ℤ →ₗ[ℤ] ℤ :=
  (MvPolynomial.aeval (fun _ : One => (1 : ℤ))).toLinearMap.comp
    ((MvPolynomial.restrictTotalDegree One ℤ 2).subtype.comp
      ((LinearMap.proj coordinate).comp
        (symmetricCoefficientPolynomialEquiv ℤ One One 2).toLinearMap))

/-- The nonlinear coefficient has value one, using its actual tensor-to-polynomial readout. -/
private theorem squareCoefficientReadout_square :
    squareCoefficientReadout (quadraticCoefficients ℤ 0 0 1) = 1 := by
  change MvPolynomial.aeval (fun _ : One => (1 : ℤ))
    (symmetricCoefficientPolynomialEquiv ℤ One One 2
      (quadraticCoefficients ℤ 0 0 1) coordinate : MvPolynomial One ℤ) = 1
  rw [quadraticCoefficients_polynomial]
  simp

/-- The two different coefficient projections detect the actual off-diagonal overlap entry. -/
private def readSplitMismatch :
    ((ℤ × ℤ) ⊗[ℤ] ((ℤ × ℤ) ⊗[ℤ] Coefficients ℤ)) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (LinearMap.snd ℤ ℤ ℤ)
      ((TensorProduct.lid ℤ ℤ).toLinearMap.comp
        (TensorProduct.map (LinearMap.fst ℤ ℤ ℤ) squareCoefficientReadout)))

/-- On actual pure tensors the detector reads outer second and inner first coefficients. -/
private theorem readSplitMismatch_tmul (a b : ℤ × ℤ) (c : Coefficients ℤ) :
    readSplitMismatch (a ⊗ₜ[ℤ] (b ⊗ₜ[ℤ] c)) = a.2 * (b.1 * squareCoefficientReadout c) := by
  simp [readSplitMismatch]

/-- The left component has the actual square coefficient and the right component has zero. -/
def splitMismatchedSquare : (ℤ × ℤ) ⊗[ℤ] Coefficients ℤ :=
  ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] quadraticCoefficients ℤ 0 0 1

/-- The mismatched local coefficient fails descent for the same actual intrinsic-coefficient datum. -/
theorem splitMismatchedSquare_not_descended :
    splitMismatchedSquare ∉ (splitCoefficientDatum ℤ).toCoaction.descended := by
  intro h
  have he := ((splitCoefficientDatum ℤ).toCoaction.descended_iff splitMismatchedSquare).mp h
  change ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ]
      ((1 : ℤ × ℤ) ⊗ₜ[ℤ] quadraticCoefficients ℤ 0 0 1) =
    (1 : ℤ × ℤ) ⊗ₜ[ℤ]
      (((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] quadraticCoefficients ℤ 0 0 1) at he
  have bad := congrArg readSplitMismatch he
  rw [readSplitMismatch_tmul, readSplitMismatch_tmul, squareCoefficientReadout_square] at bad
  norm_num at bad

/-- The same element is rejected by Part II's original compatible-chosen-element interface. -/
theorem splitMismatchedSquare_not_compatible :
    ¬ (unitDatum ℤ (ℤ × ℤ)).Compatible (splitCoefficientDatum ℤ)
      (LinearMap.toSpanSingleton (ℤ × ℤ) ((ℤ × ℤ) ⊗[ℤ] Coefficients ℤ)
        splitMismatchedSquare) := by
  intro h
  exact splitMismatchedSquare_not_descended
    ((element_compatible_iff (splitCoefficientDatum ℤ) splitMismatchedSquare).mp h)

section ActualModel

open ActualModelExamples SemanticChanges

/-- The recovered nonlinear primitive is the same quantity in the independent original Lawful model. -/
theorem splitSquare_recovers_actual_model (S : Type) [CommRing S] [Algebra ℤ S] (x : S) :
    (symmetricCoefficientNaturalEquiv ℤ One One 2
      (recoverSplitCoefficient ℤ (splitChosenCoefficient ℤ 0 0 1))).val.app S
        (fun _ => x) coordinate =
      ((model.evaluate S).obj.quantity ()
        (Assignment.cons (fun _ => x) Assignment.empty)) 0 := by
  rw [splitCoefficient_recovers, quadraticCoefficients_natural]
  simp only [map_zero, map_one, zero_mul, zero_add, one_mul]
  have h := SymmetricQuadraticExamples.quantity_actual_model S x
  rw [rankOneSymmetricMonomial_aeval, SymmetricQuadraticExamples.squareTensor_readout,
    map_one, one_mul] at h
  exact h

/-- The independently supplied actual zero primitive change accompanies the same square model. -/
def splitActualZeroChange : NaturalLinearPrimitiveChange (Interpretation.identity theory) model model :=
  ⟨LinearChangeExamples.zeroFamily, LinearChangeExamples.zeroFamily_preserves⟩

/-- Its genuine product-cover carrier agrees with the compatible local linear map above. -/
theorem splitActualZeroChange_local (s : SortName) (x : Fin 1 → ℤ × ℤ) (j : Fin 1) :
    (splitActualZeroChange.toModelHom (ℤ × ℤ)).hom.onSort s x j =
      TensorProduct.AlgebraTensorModule.rid ℤ (ℤ × ℤ) (ℤ × ℤ)
        (splitLocalH ℤ ((TensorProduct.AlgebraTensorModule.rid ℤ (ℤ × ℤ) (ℤ × ℤ)).symm (x j))) := by
  rw [NaturalLinearPrimitiveChange.toModelHom_apply, splitLocalH_carrier]
  rfl

/-- The recovered linear map agrees with the original actual primitive change on the base model. -/
theorem splitActualZeroChange_recovers (s : SortName) (x : Fin 1 → ℤ) (j : Fin 1) :
    splitRecoveredH ℤ (x j) = (splitActualZeroChange.toModelHom ℤ).hom.onSort s x j := by
  rw [splitRecoveredH_eq_zero, LinearMap.zero_apply,
    NaturalLinearPrimitiveChange.toModelHom_apply]
  rfl

/-- The actual quadratic primitive still cannot enter the linear degree chart. -/
theorem splitSquare_not_linear :
    ¬ natural.HasDegreeBounds BoundedPrimitiveBasicExamples.linearBounds :=
  SymmetricQuadraticExamples.square_not_linear

end ActualModel
end SHIGURE.PolynomialRealizations.SymmetricCoefficientSplitExamples
