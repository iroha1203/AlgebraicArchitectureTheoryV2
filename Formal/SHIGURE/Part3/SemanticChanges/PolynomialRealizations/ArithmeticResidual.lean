import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticFree

/-! # Universal coefficient test for Definition 6.1 on polynomial primitives -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.NaturalStructure

open RealizationFamilies MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {k R : Type u} [CommRing k] [CommRing R] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {rank : sig.SortType → ℕ}
  {Γ : List sig.SortType} {s : sig.SortType}
  (A : NaturalStructure R sig rank) (c : k →+* R)

/-- The generic input reads the actual term even at nonlinear primitives. -/
theorem arithmeticTerm_aeval (p : PolynomialTerm k sig Γ s)
    (S : Type u) [CommRing S] [Algebra R S]
    (x : Assignment (fun t => Fin (rank t) → S) Γ) (j : Fin (rank s)) :
    aeval (assignmentCoordinatesEquiv rank S Γ x) (extract (A.arithmeticTermMap c p) ⟨j⟩) =
      (A.arithmetic c S).value x p j := by
  have h := evaluate_extract_apply (A.arithmeticTermMap c p) S
    (assignmentCoordinatesEquiv rank S Γ x) ⟨j⟩
  simpa only [arithmeticTermMap, Equiv.symm_apply_apply] using h

/-- Test the actual Law on the generic inputs, then specialize to every algebra. -/
theorem satisfiesLaw_iff_residual_zero (L : PolynomialLaw k sig Γ s) :
    A.satisfiesLaw c L ↔ ∀ j, A.arithmeticResidual c L j = 0 := by
  constructor
  · intro h j
    let S := MvPolynomial (InputCoordinate rank Γ) R
    exact sub_eq_zero.mpr (congrFun (h S ((assignmentCoordinatesEquiv rank S Γ).symm X)) j)
  · intro h S _ _ x
    funext j
    have e := sub_eq_zero.mp (h j)
    exact (A.arithmeticTerm_aeval c L.left S x j).symm.trans
      ((congrArg (aeval (assignmentCoordinatesEquiv rank S Γ x)) e).trans
        (A.arithmeticTerm_aeval c L.right S x j))

/-- Every monomial and every output coordinate participate, including constants. -/
theorem satisfiesLaw_iff_coeff_zero (L : PolynomialLaw k sig Γ s) :
    A.satisfiesLaw c L ↔ ∀ j m, coeff m (A.arithmeticResidual c L j) = 0 := by
  rw [satisfiesLaw_iff_residual_zero]
  constructor
  · intro h j m
    rw [h j, coeff_zero]
  · intro h j
    apply MvPolynomial.ext
    intro m
    exact (h j m).trans (coeff_zero m).symm

end SHIGURE.PolynomialRealizations.NaturalStructure
