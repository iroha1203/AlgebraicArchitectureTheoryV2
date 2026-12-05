import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisAction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearCriterion

/-! # Covariance of raw translated preservation residuals

Proposition 7.9(2) acts on independent source and target structures and an
arbitrary natural linear state family. Before imposing any endpoint Law or
preservation equation, every total and quantity residual transforms as
`F_out⁻¹ r(G_inputs)`. Actual translated terms, including strict bindings,
are evaluated by the original Part I evaluator.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁)
  (A : NaturalStructure R T₀.signature m) (B : NaturalStructure R T₁.signature n)
  (H : NaturalLinearStateFamily R i.onSort m n)
  (G : PolynomialBasisFamily R m) (F : PolynomialBasisFamily R n)

omit [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial] in
/-- The target input basis cancels its inverse in the actual translated assignment. -/
theorem NaturalLinearStateFamily.changeBasis_translatedInputs
    {Γ : List T₀.signature.SortType} (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (m s) → S) Γ) :
    (((xs.map ((H.changeBasis G F).app S)).mapSorts i.onSort).map (F.natural.app S)) =
      (((xs.map (G.natural.app S)).map (H.app S)).mapSorts i.onSort) := by
  apply Assignment.ext_mapSorts i.onSort
  intro s v
  simp only [Assignment.map_apply, Assignment.mapSorts_apply,
    NaturalLinearStateFamily.changeBasis_app, PolynomialBasisFamily.apply_inverse]

/-- Raw total residual covariance on every algebra and every input assignment. -/
theorem totalStructureLinearResidual_changeBasis_aeval (f : T₀.signature.Total)
    (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (m s) → S) (T₀.signature.totalArity f).inputs)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output))) :
    aeval (assignmentCoordinatesEquiv m S _ xs)
        (totalStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
          (H.changeBasis G F).matrices f j) =
      F⁻¹.natural.app S (i.onSort (T₀.signature.totalArity f).output)
        (fun k => aeval (assignmentCoordinatesEquiv m S _ (xs.map (G.natural.app S)))
          (totalStructureLinearResidual i A B H.matrices f k)) j := by
  rw [totalStructureLinearResidual_aeval, NaturalLinearStateFamily.toNatural_matrices,
    NaturalStructure.changeBasis_total, NaturalLinearStateFamily.changeBasis_app,
    PolynomialBasisFamily.apply_inverse, NaturalStructure.term_totalValue_changeBasis,
    H.changeBasis_translatedInputs i G F S xs]
  simp_rw [totalStructureLinearResidual_aeval, NaturalLinearStateFamily.toNatural_matrices]
  exact congrFun ((F⁻¹.carrierEquiv S _).map_sub _ _).symm j

/-- Raw quantity covariance retains the actual translated value-sort output. -/
theorem quantityStructureLinearResidual_changeBasis_aeval (q : T₀.signature.Quantity)
    (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (m s) → S) (T₀.signature.quantityArity q).inputs)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output))) :
    aeval (assignmentCoordinatesEquiv m S _ xs)
        (quantityStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
          (H.changeBasis G F).matrices q j) =
      F⁻¹.natural.app S (i.onSort (T₀.signature.quantityArity q).output)
        (fun k => aeval (assignmentCoordinatesEquiv m S _ (xs.map (G.natural.app S)))
          (quantityStructureLinearResidual i A B H.matrices q k)) j := by
  rw [quantityStructureLinearResidual_aeval, NaturalLinearStateFamily.toNatural_matrices,
    NaturalStructure.changeBasis_quantity, NaturalLinearStateFamily.changeBasis_app,
    PolynomialBasisFamily.apply_inverse, NaturalStructure.term_totalValue_changeBasis,
    H.changeBasis_translatedInputs i G F S xs]
  simp_rw [quantityStructureLinearResidual_aeval, NaturalLinearStateFamily.toNatural_matrices]
  exact congrFun ((F⁻¹.carrierEquiv S _).map_sub _ _).symm j

/-- Generic extraction gives the full total residual polynomial transformation. -/
theorem totalStructureLinearResidual_changeBasis (f : T₀.signature.Total)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output))) :
    totalStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
        (H.changeBasis G F).matrices f j =
      ∑ k, C (F⁻¹ (i.onSort (T₀.signature.totalArity f).output) j k) *
        bind₁ (G.linearSubstitution (T₀.signature.totalArity f).inputs)
          (totalStructureLinearResidual i A B H.matrices f k) := by
  let P := MvPolynomial (InputCoordinate m (T₀.signature.totalArity f).inputs) R
  let xs := universalAssignment (R := R) (m := m) (T₀.signature.totalArity f).inputs
  have h := totalStructureLinearResidual_changeBasis_aeval i A B H G F f P xs j
  dsimp only [xs, universalAssignment] at h
  rw [Equiv.apply_symm_apply, aeval_X_left_apply] at h
  simp_rw [← PolynomialBasisFamily.inputMap_assignment] at h
  rw [Equiv.apply_symm_apply, PolynomialBasisFamily.inputMap_X] at h
  simpa only [PolynomialBasisFamily.natural_app, MvPolynomial.algebraMap_eq,
    aeval_eq_bind₁] using h

/-- Generic extraction gives the full quantity residual polynomial transformation. -/
theorem quantityStructureLinearResidual_changeBasis (q : T₀.signature.Quantity)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output))) :
    quantityStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
        (H.changeBasis G F).matrices q j =
      ∑ k, C (F⁻¹ (i.onSort (T₀.signature.quantityArity q).output) j k) *
        bind₁ (G.linearSubstitution (T₀.signature.quantityArity q).inputs)
          (quantityStructureLinearResidual i A B H.matrices q k) := by
  let P := MvPolynomial (InputCoordinate m (T₀.signature.quantityArity q).inputs) R
  let xs := universalAssignment (R := R) (m := m) (T₀.signature.quantityArity q).inputs
  have h := quantityStructureLinearResidual_changeBasis_aeval i A B H G F q P xs j
  dsimp only [xs, universalAssignment] at h
  rw [Equiv.apply_symm_apply, aeval_X_left_apply] at h
  simp_rw [← PolynomialBasisFamily.inputMap_assignment] at h
  rw [Equiv.apply_symm_apply, PolynomialBasisFamily.inputMap_X] at h
  simpa only [PolynomialBasisFamily.natural_app, MvPolynomial.algebraMap_eq,
    aeval_eq_bind₁] using h

/-- Every total residual monomial has the coefficient prescribed by conjugation. -/
theorem totalStructureLinearResidual_coeff_changeBasis (f : T₀.signature.Total)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output)))
    (d : InputCoordinate m (T₀.signature.totalArity f).inputs →₀ ℕ) :
    coeff d (totalStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
        (H.changeBasis G F).matrices f j) =
      ∑ k, F⁻¹ (i.onSort (T₀.signature.totalArity f).output) j k *
        coeff d (bind₁ (G.linearSubstitution (T₀.signature.totalArity f).inputs)
          (totalStructureLinearResidual i A B H.matrices f k)) := by
  rw [totalStructureLinearResidual_changeBasis]
  simp only [coeff_sum, coeff_C_mul]

/-- Every quantity output and monomial obeys the same coefficient transformation. -/
theorem quantityStructureLinearResidual_coeff_changeBasis (q : T₀.signature.Quantity)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output)))
    (d : InputCoordinate m (T₀.signature.quantityArity q).inputs →₀ ℕ) :
    coeff d (quantityStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
        (H.changeBasis G F).matrices q j) =
      ∑ k, F⁻¹ (i.onSort (T₀.signature.quantityArity q).output) j k *
        coeff d (bind₁ (G.linearSubstitution (T₀.signature.quantityArity q).inputs)
          (quantityStructureLinearResidual i A B H.matrices q k)) := by
  rw [quantityStructureLinearResidual_changeBasis]
  simp only [coeff_sum, coeff_C_mul]

/-- Inverse basis changes reflect zero of the full total residual vector. -/
theorem totalStructureLinearResidual_changeBasis_zero_iff (f : T₀.signature.Total) :
    (∀ j, totalStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
      (H.changeBasis G F).matrices f j = 0) ↔
    (∀ j, totalStructureLinearResidual i A B H.matrices f j = 0) := by
  have transport (A : NaturalStructure R T₀.signature m)
      (B : NaturalStructure R T₁.signature n)
      (H : NaturalLinearStateFamily R i.onSort m n)
      (G : PolynomialBasisFamily R m) (F : PolynomialBasisFamily R n)
      (h : ∀ j, totalStructureLinearResidual i A B H.matrices f j = 0) :
      ∀ j, totalStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
        (H.changeBasis G F).matrices f j = 0 := by
    intro j
    rw [totalStructureLinearResidual_changeBasis]
    simp only [h, map_zero, mul_zero, Finset.sum_const_zero]
  constructor
  · intro h
    have hinv := transport (A.changeBasis G) (B.changeBasis F) (H.changeBasis G F)
      G⁻¹ F⁻¹ h
    simpa only [NaturalStructure.changeBasis_mul, NaturalLinearStateFamily.changeBasis_mul,
      mul_inv_cancel, NaturalStructure.changeBasis_one,
      NaturalLinearStateFamily.changeBasis_one] using hinv
  · exact transport A B H G F

/-- Inverse basis changes also reflect zero of every quantity output. -/
theorem quantityStructureLinearResidual_changeBasis_zero_iff (q : T₀.signature.Quantity) :
    (∀ j, quantityStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
      (H.changeBasis G F).matrices q j = 0) ↔
    (∀ j, quantityStructureLinearResidual i A B H.matrices q j = 0) := by
  have transport (A : NaturalStructure R T₀.signature m)
      (B : NaturalStructure R T₁.signature n)
      (H : NaturalLinearStateFamily R i.onSort m n)
      (G : PolynomialBasisFamily R m) (F : PolynomialBasisFamily R n)
      (h : ∀ j, quantityStructureLinearResidual i A B H.matrices q j = 0) :
      ∀ j, quantityStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
        (H.changeBasis G F).matrices q j = 0 := by
    intro j
    rw [quantityStructureLinearResidual_changeBasis]
    simp only [h, map_zero, mul_zero, Finset.sum_const_zero]
  constructor
  · intro h
    have hinv := transport (A.changeBasis G) (B.changeBasis F) (H.changeBasis G F)
      G⁻¹ F⁻¹ h
    simpa only [NaturalStructure.changeBasis_mul, NaturalLinearStateFamily.changeBasis_mul,
      mul_inv_cancel, NaturalStructure.changeBasis_one,
      NaturalLinearStateFamily.changeBasis_one] using hinv
  · exact transport A B H G F

/-- Proposition 7.9(2): simultaneous zero of all raw preservation coefficients
is equivalent in both bases, before imposing any Law or preservation premise. -/
theorem structureLinearResidual_coeff_zero_changeBasis_iff :
    ((∀ f j d, coeff d (totalStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
      (H.changeBasis G F).matrices f j) = 0) ∧
     (∀ q j d, coeff d (quantityStructureLinearResidual i (A.changeBasis G) (B.changeBasis F)
      (H.changeBasis G F).matrices q j) = 0)) ↔
    ((∀ f j d, coeff d (totalStructureLinearResidual i A B H.matrices f j) = 0) ∧
     (∀ q j d, coeff d (quantityStructureLinearResidual i A B H.matrices q j) = 0)) := by
  simp_rw [← MvPolynomial.eq_zero_iff]
  exact and_congr
    (forall_congr' fun f => totalStructureLinearResidual_changeBasis_zero_iff i A B H G F f)
    (forall_congr' fun q => quantityStructureLinearResidual_changeBasis_zero_iff i A B H G F q)

end SHIGURE.PolynomialRealizations
