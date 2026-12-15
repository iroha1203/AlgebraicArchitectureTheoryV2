import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraComparison

/-! # A countable polynomial algebra for Appendix C.1 -/

namespace SHIGURE.Cotangent
open CategoryTheory PolynomialResolution

/-- Countably many variables over the integers. The algebra section gives
the quasi-isomorphism, whereas the set section fails even at zero. -/
theorem countable_comparison :
    let A := CommAlgCat.of ℤ (MvPolynomial ℕ ℤ)
    QuasiIso (toDifferentials A) ∧
      freeSection ℤ ℕ 0 ≠ name A 0 0 :=
  ⟨quasiIso_of_section (CommAlgCat.of ℤ (MvPolynomial ℕ ℤ)) (freeSection ℤ ℕ) (freeSection_spec ℤ ℕ), freeSection_ne ℤ ℕ⟩

end SHIGURE.Cotangent
