import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearResiduals

/-! # Coefficient transport of translated raw structure residuals

For arbitrary coefficient ring homomorphisms, every total and quantity residual
commutes with coefficient transport before imposing endpoint Laws. The actual
Part I translated terms and the original linear input substitutions are retained.
The coefficient statements quantify over every output and every monomial.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁)
  (A : NaturalStructure R T₀.signature m) (B : NaturalStructure R T₁.signature n)

/-- Every raw translated total residual commutes with arbitrary coefficient maps. -/
theorem totalStructureLinearResidual_baseChange {R' : Type u} [CommRing R']
    (M : StateMatrices R i.onSort m n) (g : R →+* R') (f : T₀.signature.Total)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output))) :
    totalStructureLinearResidual i (A.baseChange g) (B.baseChange g) (M.map g) f j =
      MvPolynomial.map g (totalStructureLinearResidual i A B M f j) := by
  simp only [totalStructureLinearResidual, NaturalStructure.coefficients_baseChange,
    CoefficientStructure.map, NaturalStructure.termPolynomial_baseChange,
    StateMatrices.polynomial_app_map, StateMatrices.linearSubstitution_map,
    aeval_eq_bind₁, map_sub, map_bind₁]

/-- Every raw translated quantity residual commutes with arbitrary coefficient maps. -/
theorem quantityStructureLinearResidual_baseChange {R' : Type u} [CommRing R']
    (M : StateMatrices R i.onSort m n) (g : R →+* R') (q : T₀.signature.Quantity)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output))) :
    quantityStructureLinearResidual i (A.baseChange g) (B.baseChange g) (M.map g) q j =
      MvPolynomial.map g (quantityStructureLinearResidual i A B M q j) := by
  simp only [quantityStructureLinearResidual, NaturalStructure.coefficients_baseChange,
    CoefficientStructure.map, NaturalStructure.termPolynomial_baseChange,
    StateMatrices.polynomial_app_map, StateMatrices.linearSubstitution_map,
    aeval_eq_bind₁, map_sub, map_bind₁]

/-- Coefficient transport retains each output and each total-operation monomial. -/
theorem totalStructureLinearResidual_coeff_baseChange {R' : Type u} [CommRing R']
    (M : StateMatrices R i.onSort m n) (g : R →+* R') (f : T₀.signature.Total)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output)))
    (d : InputCoordinate m (T₀.signature.totalArity f).inputs →₀ ℕ) :
    coeff d
        (totalStructureLinearResidual i (A.baseChange g) (B.baseChange g) (M.map g) f j) =
      g (coeff d (totalStructureLinearResidual i A B M f j)) := by
  rw [totalStructureLinearResidual_baseChange, coeff_map]

/-- Coefficient transport retains each output and each quantity-operation monomial. -/
theorem quantityStructureLinearResidual_coeff_baseChange {R' : Type u} [CommRing R']
    (M : StateMatrices R i.onSort m n) (g : R →+* R') (q : T₀.signature.Quantity)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output)))
    (d : InputCoordinate m (T₀.signature.quantityArity q).inputs →₀ ℕ) :
    coeff d
        (quantityStructureLinearResidual i (A.baseChange g) (B.baseChange g) (M.map g) q j) =
      g (coeff d (quantityStructureLinearResidual i A B M q j)) := by
  rw [quantityStructureLinearResidual_baseChange, coeff_map]

end SHIGURE.PolynomialRealizations
