import Formal.SHIGURE.Part4.DeformationsObstructions.CrossIso
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossSufficient

/-!
# A tensor in a self-intersection and its double (Theorem 12.9)
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor

/-- Test ideal for the third formula in (12.4). -/
abbrev two : Ideal ℤ := Ideal.span {(2 : ℤ)}

/-- A common element giving a nonzero tensor in (12.4). -/
def commonTwo : ↥(two ⊓ two) :=
  ⟨2, by simp [two, Ideal.mem_span_singleton]⟩

/-- The class of two survives and the class of four vanishes. -/
theorem two_four :
    toTensor two two commonTwo ≠ 0 ∧ toTensor two two (commonTwo + commonTwo) = 0 := by
  simp only [ne_eq, ← LinearMap.mem_ker, toTensor_ker]
  change (2 : ℤ) ∉ two * two ∧ (2 + 2 : ℤ) ∈ two * two
  rw [two, Ideal.span_singleton_mul_span_singleton]
  norm_num [Ideal.mem_span_singleton]

/-- The nonzero tensor lifts to an explicit class of Tor₁. -/
theorem two_nonzero :
    (first two two).symm (Submodule.Quotient.mk commonTwo) ≠ 0 := by
  intro h
  apply two_four.1
  rw [← first_symm_mk, h, map_zero]

/-- With the second ideal fixed, replacing the first ideal by zero makes
the comparison a quasi-isomorphism. -/
theorem two_comparisons :
    ¬ QuasiIso (comparison two two) ∧ QuasiIso (comparison ⊥ two) := by
  constructor
  · intro h
    haveI := ModuleCat.subsingleton_of_isZero ((comparison_iff two two).mp h 0)
    exact two_nonzero (Subsingleton.elim _ _)
  · exact comparison_of_flat _ _ (.inl
      (Module.Flat.of_linearEquiv (AlgEquiv.quotientBot ℤ ℤ).toLinearEquiv))

end SHIGURE.LawIntersection
