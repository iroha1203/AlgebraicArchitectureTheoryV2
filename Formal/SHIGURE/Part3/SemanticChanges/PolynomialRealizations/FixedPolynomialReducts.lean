import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalRankTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureCoefficientReadout

/-! # Fixed primitive coefficients and actual fixed reducts

The fixed-data equations of Proposition 7.9 compare all generic coefficients
of the actual reduct with the independently specified fixed natural data.
Every input position and output coordinate is retained. Their simultaneous
vanishing is equivalent to equality of the actual Part I reduct on every
coefficient algebra, with arbitrary exact shared-rank identifications.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R : Type u} [CommRing R] {S T : Signature.{u}}
  [IsEmpty T.Rel] [IsEmpty T.Partial]
  {rank : T.SortType → ℕ} {fixedRank : S.SortType → ℕ}
  (names : SignatureNames S T) (same : ∀ s, rank (names.onSort s) = fixedRank s)
  (A : NaturalStructure R T rank) (D : NaturalStructure R S fixedRank)

/-- Every total coefficient compares the actual rank-normalized reduct with fixed data. -/
def fixedTotalResidual (f : S.Total) (j : Fin (fixedRank (S.totalArity f).output)) :
    MvPolynomial (InputCoordinate fixedRank (S.totalArity f).inputs) R :=
  ((A.restrict names).changeRank (funext same)).coefficients.total f j - D.coefficients.total f j

/-- Quantity coefficients use their original typed arity and fixed output rank. -/
def fixedQuantityResidual (q : S.Quantity) (j : Fin (fixedRank (S.quantityArity q).output)) :
    MvPolynomial (InputCoordinate fixedRank (S.quantityArity q).inputs) R :=
  ((A.restrict names).changeRank (funext same)).coefficients.quantity q j -
    D.coefficients.quantity q j

/-- Fixedness is the zero locus of every actual primitive residual coefficient. -/
def FixedPolynomialReduct : Prop :=
  (∀ f j ν, coeff ν (fixedTotalResidual names same A D f j) = 0) ∧
  (∀ q j ν, coeff ν (fixedQuantityResidual names same A D q j) = 0)

/-- All fixed residual coefficients vanish exactly when the full coefficient structures agree. -/
theorem fixedPolynomialReduct_iff_coefficients :
    FixedPolynomialReduct names same A D ↔
      ((A.restrict names).changeRank (funext same)).coefficients = D.coefficients := by
  constructor
  · intro zero
    apply CoefficientStructure.ext
    · funext f j
      apply sub_eq_zero.mp
      apply MvPolynomial.ext
      intro ν
      exact (zero.1 f j ν).trans (coeff_zero ν).symm
    · funext q j
      apply sub_eq_zero.mp
      apply MvPolynomial.ext
      intro ν
      exact (zero.2 q j ν).trans (coeff_zero ν).symm
  · intro eq
    constructor
    · intro f j ν
      rw [fixedTotalResidual, eq, sub_self, coeff_zero]
    · intro q j ν
      rw [fixedQuantityResidual, eq, sub_self, coeff_zero]

/-- The coefficient criterion recovers the independently supplied natural fixed structure. -/
theorem fixedPolynomialReduct_iff_natural :
    FixedPolynomialReduct names same A D ↔
      (A.restrict names).changeRank (funext same) = D := by
  rw [fixedPolynomialReduct_iff_coefficients]
  constructor
  · intro eq
    exact NaturalStructure.coefficients_injective (R := R) (sig := S) (rank := fixedRank) eq
  · intro eq
    exact congrArg (NaturalStructure.coefficients (R := R) (sig := S) (rank := fixedRank)) eq

variable [IsEmpty S.Rel] [IsEmpty S.Partial]

/-- Proposition 7.9 and Definition 2.2: fixed coefficients mean equality of the
actual named reduct and specified data on every coefficient algebra. -/
theorem fixedPolynomialReduct_iff_actual_reduct :
    FixedPolynomialReduct names same A D ↔
      ∀ (U : Type u) [CommRing U] [Algebra R U],
        names.restrict (A.toStructure U) = D.toStructure U := by
  rw [fixedPolynomialReduct_iff_natural, NaturalStructure.eq_iff_toStructure_eq]
  constructor
  · intro same U inst alg
    simpa only [NaturalStructure.toStructure_changeRank, NaturalStructure.toStructure_restrict]
      using same U
  · intro same U inst alg
    simpa only [NaturalStructure.toStructure_changeRank, NaturalStructure.toStructure_restrict]
      using same U

end SHIGURE.PolynomialRealizations
