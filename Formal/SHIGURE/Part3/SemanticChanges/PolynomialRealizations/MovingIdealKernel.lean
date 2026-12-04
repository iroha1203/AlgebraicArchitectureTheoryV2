import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingResidualIdeal

/-! # The complete moving ideal tests exactly every original generator

This is the coefficient-level kernel condition before applying the semantic
specialization theorems. All five index summands, including both kinds of
preservation and both kinds of fixed primitive, remain quantified in full.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

variable {R S : Type u} [CommRing R] [CommRing S] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)

/-- An arbitrary ring point kills the ideal exactly when it kills all five full coefficient families. -/
theorem movingChangeIdeal_le_ker_iff_coefficients
    (φ : MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →+* S) :
    movingChangeIdeal E₀ E₁ d₀ d₁ D ≤ RingHom.ker φ ↔
      (∀ v, φ (movingSourceLawGenerator E₀ E₁ d₀ d₁ D v) = 0) ∧
      (∀ v, φ (movingTargetLawGenerator E₀ E₁ d₀ d₁ D v) = 0) ∧
      (∀ v, φ (movingPreservationGenerator E₀ E₁ d₀ d₁ D v) = 0) ∧
      (∀ v, φ (movingSourceFixedGenerator E₀ E₁ d₀ d₁ D v) = 0) ∧
      (∀ v, φ (movingTargetFixedGenerator E₀ E₁ d₀ d₁ D v) = 0) := by
  rw [movingChangeIdeal, Ideal.span_le]
  constructor
  · intro h
    exact ⟨fun v => h ⟨.inl v, rfl⟩,
      fun v => h ⟨.inr (.inl v), rfl⟩,
      fun v => h ⟨.inr (.inr (.inl v)), rfl⟩,
      fun v => h ⟨.inr (.inr (.inr (.inl v))), rfl⟩,
      fun v => h ⟨.inr (.inr (.inr (.inr v))), rfl⟩⟩
  · rintro ⟨h₀, h₁, hP, hF₀, hF₁⟩ _ ⟨v, rfl⟩
    rcases v with v | (v | (v | (v | v)))
    · exact h₀ v
    · exact h₁ v
    · exact hP v
    · exact hF₀ v
    · exact hF₁ v

end SHIGURE.PolynomialRealizations
