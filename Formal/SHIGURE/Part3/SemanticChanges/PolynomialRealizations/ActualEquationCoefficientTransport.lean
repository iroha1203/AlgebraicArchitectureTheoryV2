import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationResiduals
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TermPolynomialSubstitution

/-! # Coefficient transport of the original equation residual

Residuals are extracted from actual Part I term semantics. Arbitrary coefficient
maps transport them and every coefficient, so vanishing equations stay valid
without a flatness or nonzero-ring condition.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R S : Type u} [CommRing R] [CommRing S] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {rank : sig.SortType → ℕ}

/-- The literal equation residual commutes with independently defined semantic base change. -/
theorem ActualPolynomialEquation.residual_baseChange (E : ActualPolynomialEquation sig)
    (A : NaturalStructure R sig rank) (f : R →+* S) (j : Fin (rank E.result)) :
    E.residual (A.baseChange f) j = MvPolynomial.map f (E.residual A j) := by
  simp only [residual, NaturalStructure.termPolynomial_baseChange, map_sub]

/-- Every original monomial coefficient is transported by the same ring homomorphism. -/
theorem ActualPolynomialEquation.residual_coeff_baseChange (E : ActualPolynomialEquation sig)
    (A : NaturalStructure R sig rank) (f : R →+* S) (j : Fin (rank E.result))
    (m : InputCoordinate rank E.context →₀ ℕ) :
    coeff m (E.residual (A.baseChange f) j) = f (coeff m (E.residual A j)) := by
  rw [residual_baseChange, coeff_map]

/-- The independently constructed coefficient change preserves all residual conditions. -/
theorem ActualPolynomialEquation.coefficients_zero_baseChange (E : ActualPolynomialEquation sig)
    (A : NaturalStructure R sig rank) (f : R →+* S)
    (zero : ∀ j m, coeff m (E.residual A j) = 0) :
    ∀ j m, coeff m (E.residual (A.baseChange f) j) = 0 := by
  intro j m
  rw [residual_coeff_baseChange, zero, map_zero]

/-- Actual all-algebra Law satisfaction is preserved through residual coefficient transport. -/
theorem ActualPolynomialEquation.holds_all_baseChange (E : ActualPolynomialEquation sig)
    (A : NaturalStructure R sig rank) (f : R →+* S)
    (holds : ∀ (T : Type u) [CommRing T] [Algebra R T], E.toLaw.Holds (A.toStructure T)) :
    ∀ (T : Type u) [CommRing T] [Algebra S T], E.toLaw.Holds ((A.baseChange f).toStructure T) :=
  (E.holds_all_iff_coeff_zero (A.baseChange f)).2
    (E.coefficients_zero_baseChange A f ((E.holds_all_iff_coeff_zero A).1 holds))

end SHIGURE.PolynomialRealizations
