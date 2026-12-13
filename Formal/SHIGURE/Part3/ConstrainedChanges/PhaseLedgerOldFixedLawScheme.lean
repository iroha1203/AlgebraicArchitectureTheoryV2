import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerOldFixedLawWords

/-! # The affine scheme retaining all three fixed-law parameters -/

universe u

noncomputable section
namespace SHIGURE.ConstrainedChanges.PhaseLedger

open AlgebraicGeometry

variable (k R : Type u) [CommRing k] [CommRing R]

/-- The fixed-law closure residual uses the first two coordinates and leaves rho free. -/
def oldFixedResidual : MvPolynomial (Fin 3) k := MvPolynomial.X 1 * MvPolynomial.X 0

/-- All three coordinates of the fixed-law candidate remain named in its affine ring. -/
abbrev OldFixedRing := MvPolynomial (Fin 3) k ⧸ Ideal.span {oldFixedResidual k}

/-- The original candidate problem with the old Busy Law kept fixed. -/
def oldFixedScheme : Scheme := Spec (CommRingCat.of (OldFixedRing k))

variable [Algebra k R]

/-- Order the named parameters as δ, μ and ρ for polynomial evaluation with the old Busy law in
Example 8.15. -/
private def coordinates (p : Parameters R) : Fin 3 → R :=
  Fin.cases p.delta (Fin.cases p.mu (fun _ => p.rho))

/-- The defining ideal kills μδ, so every affine point satisfies the old closure equation of Example
8.15. -/
private theorem residual_zero : Ideal.Quotient.mk _ (oldFixedResidual k) = (0 : OldFixedRing k) :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- Old-law closure gives μδ = 0, allowing evaluation at the three named parameters of Example 8.15
to descend to the quotient. -/
private def evaluateOldFixed (p : OldFixedCandidate R) : OldFixedRing k →ₐ[k] R := by
  let f := MvPolynomial.aeval (R := k) (coordinates R p.val)
  have h : f (oldFixedResidual k) = 0 := by
    rw [oldFixedResidual, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact (oldFixedLaw_total_iff R p.val).mp p.property
  exact Ideal.Quotient.liftₐ _ f (fun a ha =>
    RingHom.mem_ker.mp ((Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr h))) ha))

/-- Read each generator under the induced algebra map to verify both inverse identities for the
fixed-law points in Example 8.15. -/
private theorem evaluateOldFixed_X (p : OldFixedCandidate R) (j : Fin 3) :
    evaluateOldFixed k R p (Ideal.Quotient.mk _ (MvPolynomial.X j)) = coordinates R p.val j := by
  rw [evaluateOldFixed, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
  exact MvPolynomial.aeval_X (coordinates R p.val) j

/-- Affine points read the original fixed-law candidates and conversely evaluate at their parameters. -/
def oldFixedPoints : (OldFixedRing k →ₐ[k] R) ≃ OldFixedCandidate R where
  toFun f := ⟨⟨f (Ideal.Quotient.mk _ (MvPolynomial.X 0)), f (Ideal.Quotient.mk _ (MvPolynomial.X 1)),
    f (Ideal.Quotient.mk _ (MvPolynomial.X 2))⟩, (oldFixedLaw_total_iff R _).mpr
      (by simpa only [oldFixedResidual, map_mul, map_zero] using congrArg f (residual_zero k))⟩
  invFun := evaluateOldFixed k R
  left_inv f := by
    apply Ideal.Quotient.algHom_ext k
    apply MvPolynomial.algHom_ext
    intro j
    change evaluateOldFixed k R _ (Ideal.Quotient.mk _ (MvPolynomial.X j)) =
      f (Ideal.Quotient.mk _ (MvPolynomial.X j))
    rw [evaluateOldFixed_X]
    fin_cases j <;> rfl
  right_inv p := Subtype.ext (Parameters.ext (evaluateOldFixed_X k R p 0)
    (evaluateOldFixed_X k R p 1) (evaluateOldFixed_X k R p 2))

end SHIGURE.ConstrainedChanges.PhaseLedger
