import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientCharts
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Intrinsic bounds on a projective symmetric algebra

## Implementation notes

We test degree by maps to polynomial rings over all coefficient algebras
that send every linear form to a polynomial of degree at most one.
Such maps compose with change of coefficients even when the new algebra
is nonflat. In every free frame this test is exactly the usual total
degree bound, including over rings with nilpotents or the zero ring.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open MvPolynomial SymmetricAlgebra

noncomputable section

variable {R : Type u} [CommRing R] {P : Presentation R}

/-- Substitution by affine linear polynomials over a new ring cannot raise
the degree. The estimate uses the actual support over the old ring. -/
theorem degree_substitution {S : Type u} [CommRing S] [Algebra R S] {m n : ℕ}
    (e : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin n) S)
    (h : ∀ i, (e (X i)).totalDegree ≤ 1) (p : MvPolynomial (Fin m) R) :
    (e p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [monomial_eq, map_mul, algHom_C, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod, map_prod]
  refine (totalDegree_finset_prod _ _).trans (le_trans ?_ (le_totalDegree hs))
  apply Finset.sum_le_sum
  intro i _
  rw [map_pow]
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (h i)).trans (mul_one _).le)

/-- The bounded ambient functions form an intrinsic submodule of each
symmetric algebra. No choice of basis or cover occurs in this definition. -/
def Presentation.bounded (P : Presentation R) (d : ℕ) : Submodule R (Sym R P.ambient) where
  carrier := {p | ∀ (S : Type u) [CommRing S] [Algebra R S] (n : ℕ)
    (e : Sym R P.ambient →ₐ[R] MvPolynomial (Fin n) S),
    (∀ l, (e (ι R _ l)).totalDegree ≤ 1) → (e p).totalDegree ≤ d}
  zero_mem' := by
    intro S _ _ n e _
    rw [map_zero, totalDegree_zero]
    exact Nat.zero_le _
  add_mem' := by
    intro p q hp hq S _ _ n e h
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le (hp S n e h) (hq S n e h))
  smul_mem' := by
    intro r p hp S _ _ n e h
    rw [map_smul]
    exact (totalDegree_smul_le r (e p)).trans (hp S n e h)

namespace Frame

variable (B : Frame P)

/-- Every linear form of the original module is a linear polynomial in
these coordinates, even when the frame rank vanishes. -/
theorem degree_linear (l : Module.Dual R P.ambient) :
    (B.ambient (ι R _ l)).totalDegree ≤ 1 := by
  rw [← B.basis.dualBasis.sum_repr l, map_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro i _
  rw [map_smul, map_smul, B.ambient_basis]
  apply (totalDegree_smul_le _ _).trans
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim (X i : MvPolynomial _ R) 0, totalDegree_zero]
    exact Nat.zero_le _
  · exact (totalDegree_X i).le

/-- The intrinsic filtration in an arbitrary trivialization is precisely
the ordinary total degree filtration of the full polynomial ring. -/
theorem bounded_iff (p : Sym R P.ambient) (d : ℕ) :
    p ∈ P.bounded d ↔ (B.ambient p).totalDegree ≤ d := by
  constructor
  · intro hp
    exact hp R B.rank B.ambient.toAlgHom B.degree_linear
  · intro hp S _ _ n e h
    let k := e.comp B.ambient.symm.toAlgHom
    have hk (i : Fin B.rank) : (k (X i)).totalDegree ≤ 1 := by
      change (e (B.ambient.symm (X i))).totalDegree ≤ 1
      rw [← B.ambient_basis, AlgEquiv.symm_apply_apply]
      exact h _
    have he := (degree_substitution k hk (B.ambient p)).trans hp
    change (e (B.ambient.symm (B.ambient p))).totalDegree ≤ d at he
    rwa [AlgEquiv.symm_apply_apply] at he

/-- Testing all linear forms for membership in a submodule needs only
the coordinate basis of the chosen chart. -/
theorem test_basis {N : Type u} [AddCommGroup N] [Module R N]
    (f : Module.Dual R P.ambient →ₗ[R] N) (U : Submodule R N) :
    (∀ l, f l ∈ U) ↔ ∀ i, f (B.basis.dualBasis i) ∈ U := by
  refine ⟨fun h _ => h _, fun h l => ?_⟩
  rw [← B.basis.dualBasis.sum_repr l, map_sum]
  apply U.sum_mem
  intro i _
  rw [map_smul]
  exact U.smul_mem _ (h i)

end Frame

end

end SHIGURE.Reconstruction.ProjectiveEquation
