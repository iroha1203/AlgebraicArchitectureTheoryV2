import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearResidualIdeal

/-! # Specialization of the actual universal primitive residuals

Theorem 7.8 uses each universal matrix coefficient as a parameter. Specializing
these parameters transports the actual source and target models through two
successive coefficient maps. The algebra-homomorphism compatibility identifies
that composite with direct transport from the original coefficient ring.

The resulting coefficient identities connect the generated ideal to preservation
of every primitive on every algebra over the specialized coefficient ring.
Primitive-symbol families and their individual monomial indices remain arbitrary.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R : Type u} [CommRing R]

/-- Scalar restriction through an intermediate algebra equals direct restriction;
this API lemma discharges the two-stage model transport in Theorem 7.8. -/
theorem NaturalModel.baseChange_algebraMap
    {P S : Type u} [CommRing P] [CommRing S] [Algebra R P] [Algebra R S]
    {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (C : NaturalModel R T rank)
    (φ : P →ₐ[R] S) :
    (C.baseChange (algebraMap R P)).baseChange φ.toRingHom =
      C.baseChange (algebraMap R S) := by
  rw [NaturalModel.baseChange_comp]
  apply congrArg (fun f : R →+* S => C.baseChange f)
  exact RingHom.ext (fun r => congrArg (fun f : R →+* S => f r) φ.comp_algebraMap)

variable {T₀ T₁ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁) (A : NaturalModel R T₀ m) (B : NaturalModel R T₁ n)
  (fixed : Set T₀.signature.SortType)
  (ranks : ∀ s ∈ fixed, n (i.onSort s) = m s)
  {S : Type u} [CommRing S] [Algebra R S]

/-- Theorem 7.8: each universal total-operation coefficient specializes to
the coefficient of the actual residual for the specialized matrix and models. -/
theorem universalTotalLinearResidual_coeff_specialize
    (φ : UniversalMatrixRing R i.onSort m n fixed →ₐ[R] S)
    (f : T₀.signature.Total)
    (j : Fin (n (i.onSort (T₀.signature.totalArity f).output)))
    (d : InputCoordinate m (T₀.signature.totalArity f).inputs →₀ ℕ) :
    φ (coeff d (universalTotalLinearResidual i A B fixed ranks f j)) =
      coeff d (totalLinearResidual i (A.baseChange (algebraMap R S))
        (B.baseChange (algebraMap R S))
        ((universalStateMatrix (R := R) fixed ranks).map φ.toRingHom) f j) := by
  have h := totalLinearResidual_coeff_baseChange i
    (A.baseChange (algebraMap R (UniversalMatrixRing R i.onSort m n fixed)))
    (B.baseChange (algebraMap R (UniversalMatrixRing R i.onSort m n fixed)))
    (universalStateMatrix (R := R) fixed ranks) φ.toRingHom f j d
  rw [NaturalModel.baseChange_algebraMap A φ, NaturalModel.baseChange_algebraMap B φ] at h
  exact h.symm

/-- Theorem 7.8: quantity coefficients specialize with their original typed
inputs and value-sort comparison, by the same actual two-stage model transport. -/
theorem universalQuantityLinearResidual_coeff_specialize
    (φ : UniversalMatrixRing R i.onSort m n fixed →ₐ[R] S)
    (q : T₀.signature.Quantity)
    (j : Fin (n (i.onSort (T₀.signature.quantityArity q).output)))
    (d : InputCoordinate m (T₀.signature.quantityArity q).inputs →₀ ℕ) :
    φ (coeff d (universalQuantityLinearResidual i A B fixed ranks q j)) =
      coeff d (quantityLinearResidual i (A.baseChange (algebraMap R S))
        (B.baseChange (algebraMap R S))
        ((universalStateMatrix (R := R) fixed ranks).map φ.toRingHom) q j) := by
  have h := quantityLinearResidual_coeff_baseChange i
    (A.baseChange (algebraMap R (UniversalMatrixRing R i.onSort m n fixed)))
    (B.baseChange (algebraMap R (UniversalMatrixRing R i.onSort m n fixed)))
    (universalStateMatrix (R := R) fixed ranks) φ.toRingHom q j d
  rw [NaturalModel.baseChange_algebraMap A φ, NaturalModel.baseChange_algebraMap B φ] at h
  exact h.symm

/-- Theorem 7.8: the generated ideal vanishes exactly when the independently
defined natural linear family preserves every actual primitive on all S-algebras. -/
theorem linearHomResidualIdeal_le_ker_iff_preserves
    (φ : UniversalMatrixRing R i.onSort m n fixed →ₐ[R] S) :
    linearHomResidualIdeal i A B fixed ranks ≤ RingHom.ker φ.toRingHom ↔
      LinearPreservesAll i (A.baseChange (algebraMap R S))
        (B.baseChange (algebraMap R S))
        ((universalStateMatrix (R := R) fixed ranks).map φ.toRingHom).toNatural := by
  rw [linearHomResidualIdeal_le_ker_iff, linearPreservesAll_iff_coeff_zero]
  constructor
  · rintro ⟨ht, hq⟩
    constructor
    · intro f j d
      exact (universalTotalLinearResidual_coeff_specialize i A B fixed ranks φ f j d).symm.trans
        (ht f j d)
    · intro q j d
      exact (universalQuantityLinearResidual_coeff_specialize i A B fixed ranks φ q j d).symm.trans
        (hq q j d)
  · rintro ⟨ht, hq⟩
    constructor
    · intro f j d
      exact (universalTotalLinearResidual_coeff_specialize i A B fixed ranks φ f j d).trans
        (ht f j d)
    · intro q j d
      exact (universalQuantityLinearResidual_coeff_specialize i A B fixed ranks φ q j d).trans
        (hq q j d)

end SHIGURE.PolynomialRealizations
