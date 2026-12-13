import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSubstitution
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticCoefficientTransport
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Generic substitution and coefficient change for Chapter 6 formulas -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.NaturalStructure

open RealizationFamilies MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {k R : Type u} [CommRing k] [CommRing R] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {rank : sig.SortType → ℕ}
  {Γ Δ : List sig.SortType} {s : sig.SortType}
  (A : NaturalStructure R sig rank) (c : k →+* R)

/-- Each input position is replaced by the coordinate polynomial of its actual term. -/
def arithmeticArguments (θ : ArithmeticSubstitution k sig Γ Δ) :
    InputCoordinate rank Γ → MvPolynomial (InputCoordinate rank Δ) R :=
  fun p => extract (A.arithmeticTermMap c (θ p.1.2)) ⟨p.2⟩

/-- The free coefficient form of Proposition 7.9(4) uses simultaneous polynomial substitution. -/
theorem arithmeticTerm_substitute (p : PolynomialTerm k sig Γ s)
    (θ : ArithmeticSubstitution k sig Γ Δ) (j : Fin (rank s)) :
    extract (A.arithmeticTermMap c (substituteArithmetic θ p)) ⟨j⟩ =
      bind₁ (A.arithmeticArguments c θ) (extract (A.arithmeticTermMap c p) ⟨j⟩) := by
  rw [← aeval_eq_bind₁]
  let P := MvPolynomial (InputCoordinate rank Δ) R
  let xs := (assignmentCoordinatesEquiv rank P Δ).symm X
  change (A.arithmetic c P).value xs (substituteArithmetic θ p) j = _
  rw [CarrierArithmetic.value_substitute]
  exact (A.arithmeticTerm_aeval c p P
    ⟨fun i => (A.arithmetic c P).value xs (θ i)⟩ j).symm

/-- Scalar restriction commutes with substitution even when specialization drops the degree. -/
theorem arithmeticTerm_substitute_map {S : Type u} [CommRing S] (f : R →+* S)
    (p : PolynomialTerm k sig Γ s) (θ : ArithmeticSubstitution k sig Γ Δ) (j : Fin (rank s)) :
    MvPolynomial.map f (bind₁ (A.arithmeticArguments c θ)
      (extract (A.arithmeticTermMap c p) ⟨j⟩)) =
      bind₁ ((A.baseChange f).arithmeticArguments (f.comp c) θ)
        (extract ((A.baseChange f).arithmeticTermMap (f.comp c) p) ⟨j⟩) := by
  rw [← arithmeticTerm_substitute, ← arithmeticTerm_substitute,
    extract_arithmeticTermMap_baseChange]

/-- Extract the two generic coordinates of a residual without reducing the evaluator. -/
theorem arithmeticResidual_eq_sub (L : PolynomialLaw k sig Γ s) (j : Fin (rank s)) :
    A.arithmeticResidual c L j =
      extract (A.arithmeticTermMap c L.left) ⟨j⟩ - extract (A.arithmeticTermMap c L.right) ⟨j⟩ :=
  rfl

/-- The full coefficient test after a substitution and arbitrary specialization.
The polynomial on the right is computed entirely in the original chart. -/
theorem satisfiesLaw_substitute_baseChange_iff {S : Type u} [CommRing S] (f : R →+* S)
    (L : PolynomialLaw k sig Γ s) (θ : ArithmeticSubstitution k sig Γ Δ) :
    (A.baseChange f).satisfiesLaw (f.comp c)
      (⟨substituteArithmetic θ L.left, substituteArithmetic θ L.right⟩ : PolynomialLaw k sig Δ s) ↔
    ∀ j m, f (coeff m (bind₁ (A.arithmeticArguments c θ) (A.arithmeticResidual c L j))) = 0 := by
  rw [satisfiesLaw_iff_coeff_zero]
  refine forall_congr' fun j => forall_congr' fun m => ?_
  rw [← coeff_map]
  simp only [arithmeticResidual_eq_sub, map_sub, A.arithmeticTerm_substitute_map c f,
    (A.baseChange f).arithmeticTerm_substitute]

end SHIGURE.PolynomialRealizations.NaturalStructure
