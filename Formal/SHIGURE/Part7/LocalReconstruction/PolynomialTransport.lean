import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialGraphs

/-! # Coordinate and coefficient tests for free graph transport

## Implementation notes

The transport criterion of Theorem 22.2a(3) checks every monomial, with
zero coefficients outside the stored support. Comparing just the two
lists of nonzero coefficients would reject coefficient annihilation and
could accept new monomials at the target. We use the actual finite supports
of the reconstructed polynomials. The criterion works for any equivalence
of input positions and any equivalence of the output positions.
-/

universe u v

namespace SHIGURE.Reconstruction.Polynomial.Graph

open MvPolynomial

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] {ι κ ι' κ' : Type v}
  (G : Graph R ι κ) (H : Graph S ι' κ') (φ : R →+* S) (e : ι ≃ ι') (f : κ ≃ κ')

/-- A comparison of all singleton values after relabelling and restricting tests. -/
def Transports : Prop :=
  ∀ (A : CommAlgCat.{max u v} S) (x : ι' → A) (j : κ),
    G.app (restrictTest φ A) (x ∘ e) j = H.app A x (f j)

/-- Every coefficient is tested against its corresponding monomial at the target. -/
def CoefficientTests : Prop :=
  ∀ (j : κ) (m : ι →₀ ℕ), φ (coeff m (G.polynomial j)) =
    coeff (Finsupp.equivMapDomain e m) (H.polynomial (f j))

/-- Transport of all graph values is equivalent to mapping the original coefficients
and renaming the input coordinates of the recovered polynomial tuple. -/
theorem transports_iff_polynomial :
    G.Transports H φ e f ↔
      ∀ j, rename e (MvPolynomial.map φ (G.polynomial j)) = H.polynomial (f j) := by
  constructor
  · intro h j
    have h' := h (CommAlgCat.of S (MvPolynomial ι' S)) X j
    rw [← G.polynomial_change, ← aeval_X_left_apply (rename e _), aeval_rename,
      aeval_polynomial, G.app_change φ (CommAlgCat.of S (MvPolynomial ι' S))]
    exact h'
  · intro h A x j
    rw [← G.app_change φ A, ← (G.change φ).aeval_polynomial, ← H.aeval_polynomial,
      ← h, G.polynomial_change, aeval_rename]

/-- Checking the exponent correspondence in both directions includes all target
monomials, even if the original polynomial vanishes identically. -/
theorem coefficientTests_iff_polynomial :
    G.CoefficientTests H φ e f ↔
      ∀ j, rename e (MvPolynomial.map φ (G.polynomial j)) = H.polynomial (f j) := by
  constructor
  · intro h j
    apply MvPolynomial.ext
    intro n
    obtain ⟨m, hm⟩ := (Finsupp.equivCongrLeft e).surjective n
    change Finsupp.equivMapDomain e m = n at hm
    rw [← hm, ← h j m, Finsupp.equivMapDomain_eq_mapDomain,
      coeff_rename_mapDomain _ e.injective, coeff_map]
  · intro h j m
    rw [← h, Finsupp.equivMapDomain_eq_mapDomain, coeff_rename_mapDomain _ e.injective, coeff_map]

/-- Theorem 22.2a(3). Monomial tests and all-algebra value tests are equivalent. -/
theorem transports_iff_coefficients :
    G.Transports H φ e f ↔ G.CoefficientTests H φ e f :=
  (G.transports_iff_polynomial H φ e f).trans (G.coefficientTests_iff_polynomial H φ e f).symm

/-- The test on each output only needs the finite union of the two supports,
pulled back along the given coordinate bijection. -/
theorem coefficientTests_iff_support :
    G.CoefficientTests H φ e f ↔ ∀ (j : κ) (m : ι →₀ ℕ),
      m ∈ (G.polynomial j).support ∨
        Finsupp.equivMapDomain e m ∈ (H.polynomial (f j)).support →
      φ (coeff m (G.polynomial j)) = coeff (Finsupp.equivMapDomain e m) (H.polynomial (f j)) := by
  refine ⟨fun h j m _ => h j m, ?_⟩
  intro h j m
  by_cases hs : m ∈ (G.polynomial j).support
  · exact h j m (Or.inl hs)
  by_cases ht : Finsupp.equivMapDomain e m ∈ (H.polynomial (f j)).support
  · exact h j m (Or.inr ht)
  rw [notMem_support_iff.mp hs, notMem_support_iff.mp ht, map_zero]

/-- A nonzero coefficient may disappear. The projection to the first factor
carries the graph of `(0,1)x` to the zero graph. -/
theorem annihilated_coefficient_admitted :
    (readPolynomial (fun _ : Unit => C ((0, 1) : ℤ × ℤ) * X ())).Transports
      (readPolynomial (fun _ => 0)) (RingHom.fst ℤ ℤ) (Equiv.refl Unit) (Equiv.refl Unit) := by
  rw [transports_iff_polynomial]
  intro j
  simp [polynomial_readPolynomial]

/-- A target linear monomial with no original coefficient is rejected, even
when the original support is empty. -/
theorem extra_target_monomial_rejected :
    ¬ (readPolynomial (fun _ : Unit => (0 : MvPolynomial Unit (ℤ × ℤ)))).Transports
      (readPolynomial (fun _ => X ())) (RingHom.fst ℤ ℤ) (Equiv.refl Unit) (Equiv.refl Unit) := by
  rw [transports_iff_polynomial]
  intro h
  have e := h ()
  rw [polynomial_readPolynomial, polynomial_readPolynomial, map_zero, map_zero] at e
  exact X_ne_zero () e.symm

end

end SHIGURE.Reconstruction.Polynomial.Graph
