import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Smooth.Basic

/-!
# Splitting the sequence of differentials in Appendix C.1

In each degree of the polynomial resolution for comparison 3, the relative polynomial
algebra is formally smooth. Jacobi–Zariski gives injectivity on the left, and projectivity
of the relative differentials splits the surjection on the right.
-/

namespace SHIGURE.Transitivity
open scoped TensorProduct

/-- For the polynomial step of Appendix C.1, comparison 3, the canonical map on
differentials has a linear retraction. This permits arbitrary further base change
even when the coefficient algebra is not flat. The index type is unrestricted. -/
theorem polynomial_left_inverse (k P ι : Type*) [CommRing k] [CommRing P] [Algebra k P] :
    ∃ r : Ω[MvPolynomial ι P⁄k] →ₗ[MvPolynomial ι P] MvPolynomial ι P ⊗[P] Ω[P⁄k],
      r.comp (KaehlerDifferential.mapBaseChange k P (MvPolynomial ι P)) = LinearMap.id := by
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange k P (MvPolynomial ι P)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ :=
      (Algebra.H1Cotangent.exact_δ_mapBaseChange k P (MvPolynomial ι P) x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  have hex := KaehlerDifferential.exact_mapBaseChange_map k P (MvPolynomial ι P)
  have hsurj := KaehlerDifferential.map_surjective k P (MvPolynomial ι P)
  exact ((hex.split_tfae'.out 0 1 rfl rfl).mp
    ⟨hinj, Module.projective_lifting_property _ _ hsurj⟩).2

end SHIGURE.Transitivity
