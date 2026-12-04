import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PrimitiveLinearResiduals

/-! # Translated linear residuals before imposing the endpoint Laws

Proposition 7.9 varies the primitive coefficients before restricting to their
Lawful locus. These residuals therefore accept independent natural structures.
They use the original Part I translation and retain every output and monomial.
On actual natural models they are exactly the existing Theorem 7.8 residuals.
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

/-- Every translated total residual, with no Law hypothesis on either endpoint. -/
def totalStructureLinearResidual (M : StateMatrices R i.onSort m n) (f : T₀.signature.Total)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output))) :
    MvPolynomial (InputCoordinate m (T₀.signature.totalArity f).inputs) R :=
  M.toNatural.app _ _ (A.coefficients.total f) j -
    aeval (M.linearSubstitution i (T₀.signature.totalArity f).inputs)
      (show MvPolynomial (InputCoordinate n
        ((T₀.signature.totalArity f).inputs.map i.onSort)) R from
        B.termPolynomial (i.translation.operation (.total f)) j)

/-- Every translated quantity residual, including its actual value-sort component. -/
def quantityStructureLinearResidual (M : StateMatrices R i.onSort m n)
    (q : T₀.signature.Quantity)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output))) :
    MvPolynomial (InputCoordinate m (T₀.signature.quantityArity q).inputs) R :=
  M.toNatural.app _ _ (A.coefficients.quantity q) j -
    aeval (M.linearSubstitution i (T₀.signature.quantityArity q).inputs)
      (show MvPolynomial (InputCoordinate n
        ((T₀.signature.quantityArity q).inputs.map i.onSort)) R from
        B.termPolynomial (i.translation.operation (.quantity q)) j)

/-- Literal compatibility with the existing residual on actual source and target models. -/
theorem totalStructureLinearResidual_models (A : NaturalModel R T₀ m)
    (B : NaturalModel R T₁ n) (M : StateMatrices R i.onSort m n) (f : T₀.signature.Total)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output))) :
    totalStructureLinearResidual i A.val B.val M f j = totalLinearResidual i A B M f j := rfl

/-- The quantity residual retains the same actual-model interpretation. -/
theorem quantityStructureLinearResidual_models (A : NaturalModel R T₀ m)
    (B : NaturalModel R T₁ n) (M : StateMatrices R i.onSort m n) (q : T₀.signature.Quantity)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output))) :
    quantityStructureLinearResidual i A.val B.val M q j =
      quantityLinearResidual i A B M q j := rfl

end SHIGURE.PolynomialRealizations
