import Formal.SHIGURE.Part4.HomologicalFoundations.TransSequence

/-! # The polynomial sequence with explicitly transported algebra structures (C.1) -/

namespace SHIGURE.Transitivity

/-- Fix the canonical polynomial algebra before introducing other actions. -/
noncomputable abbrev polyBase (k P ι : Type*) [CommRing k] [CommRing P] [Algebra k P] :
    Algebra k (MvPolynomial ι P) := inferInstance

/-- The algebra structures supplied by maps in a tower can have different
scalar multiplication implementations from the polynomial instances.
Agreement of their structural maps suffices to transport exactness. -/
theorem polynomial_sequence (k P A ι : Type*) [CommRing k] [CommRing P] [CommRing A]
    [Algebra k P] [Algebra P A] [Algebra (MvPolynomial ι P) A]
    (s : Algebra k (MvPolynomial ι P)) (t : Algebra P (MvPolynomial ι P))
    (hs : s = polyBase k P ι)
    (ht : t = polyBase P P ι) :
    letI := s
    letI := t
    ∀ [IsScalarTower k P (MvPolynomial ι P)] [IsScalarTower P (MvPolynomial ι P) A],
    Function.Injective (fromBase k P (MvPolynomial ι P) A) ∧
    Function.Exact (fromBase k P (MvPolynomial ι P) A) (toRelative k P (MvPolynomial ι P) A) ∧
    Function.Surjective (toRelative k P (MvPolynomial ι P) A) := by
  subst s t
  intro _ _
  exact forms_short_exact k P A ι

end SHIGURE.Transitivity
