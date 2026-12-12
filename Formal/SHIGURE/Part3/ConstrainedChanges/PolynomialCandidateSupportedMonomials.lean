import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedMonomialCoefficients

/-! # Bounded monomials under the input renaming of Theorem 8.6

## Implementation notes

Construction 7.5 retains the ordered inputs of each selected primitive.
The input equivalence acts on exponents by reindexing the finite support.
An enumeration of monomials would introduce choices unrelated to the
coefficient indices of Definition 8.5.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open PolynomialRealizations

variable {I J : Type u} (e : I ≃ J) (d : ℕ)

/-- API for Theorem 8.6. The typed input equivalence from Construction 7.5
preserves the total degree bound of Definition 8.5, including degree zero. -/
def supportedMonomialEquiv : BoundedMonomial I d ≃ BoundedMonomial J d :=
  Equiv.subtypeEquiv (Finsupp.equivCongrLeft e) (fun ν => by
    change ν.sum (fun _ n => n) ≤ d ↔ (Finsupp.equivMapDomain e ν).sum (fun _ n => n) ≤ d
    rw [Finsupp.sum_equivMapDomain])

/-- API for Theorem 8.6. Lemma 8.4 reads a primitive coefficient over
any commutative ring. With the finite input positions of Definition 8.5,
renaming its polynomial selects exactly the inverse monomial index. -/
theorem supportedMonomialEquiv_coeff [Finite I] {R : Type u} [CommRing R]
    (c : BoundedMonomial I d → R) (ν : BoundedMonomial J d) :
    MvPolynomial.coeff ν.val
      (MvPolynomial.rename e (boundedPolynomialEquiv R I d c).val) =
        c ((supportedMonomialEquiv e d).symm ν) := by
  obtain ⟨μ, rfl⟩ := (supportedMonomialEquiv e d).surjective ν
  rw [Equiv.symm_apply_apply]
  change MvPolynomial.coeff (Finsupp.equivMapDomain e μ.val)
    (MvPolynomial.rename e (boundedPolynomialEquiv R I d c).val) = c μ
  rw [Finsupp.equivMapDomain_eq_mapDomain, MvPolynomial.coeff_rename_mapDomain e e.injective]
  exact boundedPolynomialEquiv_coeff R I d c μ

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
