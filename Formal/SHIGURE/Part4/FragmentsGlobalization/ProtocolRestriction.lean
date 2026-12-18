import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolStage
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolLine
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolScheme

/-! # Finite protocol arrows as points of the affine line -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory
variable {R : Type u} [CommRing R] (a : ℕ → R) (S : Type u) [CommRing S] [Algebra R S]

open SemanticChanges.AffineProtocol

/-- An actual point of the line represents an arbitrary finite native arrow. -/
def finitePoints (n : ℕ) :
    (specOver (k := R) S ⟶ line R) ≃ Stage (algebraMap R S ∘ a) n :=
  (value S).trans (terminal _ n).symm

/-- Every test-algebra map carries the free coordinate to its image. -/
theorem finite_natural {T : Type u} [CommRing T] [Algebra R T]
    (g : S →ₐ[R] T) (p : specOver (k := R) S ⟶ line R) (n : ℕ) :
    terminal _ n (finitePoints a T n (specOverMap g ≫ p)) =
      g (terminal _ n (finitePoints a S n p)) := by
  simp only [finitePoints,Equiv.trans_apply,Equiv.apply_symm_apply,value_natural]

/-- The scheme map recovers the actual restriction of all shared states. -/
theorem finite_step (n : ℕ) (p : specOver (k := R) S ⟶ line R) :
    finitePoints a S n (p ≫ step a n) = drop (finitePoints a S (n+1) p) := by
  apply (terminal _ n).injective
  rw [transition]
  simp only [finitePoints,Equiv.trans_apply,Equiv.apply_symm_apply,step_value,
    Function.comp_apply]

/-- Projection from the full scheme to the n-th affine line. -/
def projection (n : ℕ) : scheme a ⟶ line R :=
  specOverMap (Polynomial.aeval (R := R)
    (Ideal.Quotient.mk (relations a) (MvPolynomial.X n)))

/-- Reading the full point on the line gives exactly the native finite arrow. -/
theorem finite_restrict (n : ℕ) (p : specOver (k := R) S ⟶ scheme a) :
    finitePoints a S n (p ≫ projection a n) =
      FiniteFragment.restrictHom n (represented a S p) := by
  apply (terminal _ n).injective
  rw [restrict_terminal]
  simp only [represented,finitePoints,Equiv.trans_apply,Equiv.apply_symm_apply]
  obtain ⟨f,rfl⟩ := (affineAlgebraPointEquiv (R := R) (Coordinate a) S).symm.surjective p
  rw [affineAlgebraPointEquiv_symm,value_natural]
  simp only [projection,value,Equiv.trans_apply,
    evaluate,Equiv.coe_fn_mk,pointsEquiv,algebraPoints_apply]
  let q : Polynomial R →ₐ[R] Coordinate a :=
    Polynomial.aeval (Ideal.Quotient.mk (relations a) (MvPolynomial.X n))
  exact (congrArg (fun k : Polynomial R →ₐ[R] Coordinate a => f (k Polynomial.X))
      (affineAlgebraPointEquiv_specOverMap _ _ q)).trans
    ((congrArg f (Polynomial.aeval_X _)).trans
      (congrArg (fun k : Coordinate a →ₐ[R] S =>
        k (Ideal.Quotient.mk (relations a) (MvPolynomial.X n)))
        (affineAlgebraPointEquiv_specOverMap _ _ f)).symm)

end SHIGURE.Protocol
