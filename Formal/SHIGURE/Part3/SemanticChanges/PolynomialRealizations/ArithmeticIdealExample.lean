import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticIdeal
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticExample

/-! # Specialization tests for the finite ideal of the doubling Law -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticExample

/-- Use one actual Law with its original context and output sort. -/
def equations (_ : Unit) : ArithmeticEquation ℤ signature := ⟨[()], (), twice⟩

/-- Doubling kills the ideal after any specialization, including reduction mod two. -/
theorem doubling_kills {S : Type} [CommRing S] (φ : ℤ →ₐ[ℤ] S) :
    (scaling 2).arithmeticIdeal equations ≤ RingHom.ker φ.toRingHom := by
  rw [NaturalStructure.arithmeticIdeal_le_ker_iff]
  intro i
  have h := (scaling 2).satisfiesLaw_baseChange (algebraMap ℤ ℤ) φ.toRingHom twice doubling
  have hc : φ.toRingHom.comp (algebraMap ℤ ℤ) = algebraMap ℤ S := φ.comp_algebraMap
  rw [hc] at h
  exact h

/-- The unchanged integer identity fails the same ideal test. -/
theorem identity_does_not_kill :
    ¬ (scaling 1).arithmeticIdeal equations ≤ RingHom.ker (AlgHom.id ℤ ℤ).toRingHom := by
  rw [NaturalStructure.arithmeticIdeal_le_ker_iff]
  intro h
  have e := h ()
  change ((scaling 1).baseChange (RingHom.id ℤ)).satisfiesLaw (RingHom.id ℤ) twice at e
  rw [NaturalStructure.baseChange_id] at e
  exact identity_fails e

end SHIGURE.PolynomialRealizations.ArithmeticExample
