import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPrimitiveAmbient
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearResiduals
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearResidualIdeal

/-! # All Law, preservation and fixed-data coefficients in one ambient ideal

Every residual retains its actual typed input context and every monomial.
Endpoint degree bounds constrain primitive variables only; they do not truncate
translated terms, Law residuals or differences from the independently fixed data.
The universal endpoints are raw natural structures, with no Law certificate.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

/-- All coefficients of a small family of actual typed equations. -/
abbrev EquationCoefficientIndex {sig : Signature.{u}} {I : Type u}
    (rank : sig.SortType → ℕ) (E : I → ActualPolynomialEquation sig) :=
  Σ a : I, Fin (rank (E a).result) × (InputCoordinate rank (E a).context →₀ ℕ)

/-- All primitive coefficients, with no degree truncation on a fixed-data residual. -/
abbrev UnboundedPrimitiveCoefficientIndex {sig : Signature.{u}} (rank : sig.SortType → ℕ) :=
  (Σ f : sig.Total, Fin (rank (sig.totalArity f).output) ×
    (InputCoordinate rank (sig.totalArity f).inputs →₀ ℕ)) ⊕
  (Σ q : sig.Quantity, Fin (rank (sig.quantityArity q).output) ×
    (InputCoordinate rank (sig.quantityArity q).inputs →₀ ℕ))

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)

/-- Source/target Laws, translated total/quantity preservation, and both fixed reducts. -/
abbrev MovingResidualIndex :=
  EquationCoefficientIndex m E₀ ⊕ (EquationCoefficientIndex n E₁ ⊕
    (LinearResidualIndex (m := m) (n := n) i ⊕
      (UnboundedPrimitiveCoefficientIndex ρ ⊕ UnboundedPrimitiveCoefficientIndex ρ)))

/-- Each actual source Law contributes all its output and monomial coefficients. -/
def movingSourceLawGenerator : EquationCoefficientIndex m E₀ →
    MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts
  | ⟨a, j, ν⟩ => coeff ν ((E₀ a).residual (movingUniversalSource d₀ d₁ D) j)

/-- The target Law family is imposed independently of the source coefficients. -/
def movingTargetLawGenerator : EquationCoefficientIndex n E₁ →
    MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts
  | ⟨a, j, ν⟩ => coeff ν ((E₁ a).residual (movingUniversalTarget d₀ d₁ D) j)

/-- All translated total and quantity equations on the universally varying endpoints and H. -/
def movingPreservationGenerator : LinearResidualIndex (m := m) (n := n) i →
    MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts
  | .inl ⟨f, j, ν⟩ => coeff ν (totalStructureLinearResidual i
      (movingUniversalSource d₀ d₁ D) (movingUniversalTarget d₀ d₁ D)
      (movingUniversalMatrix d₀ d₁ D) f j)
  | .inr ⟨q, j, ν⟩ => coeff ν (quantityStructureLinearResidual i
      (movingUniversalSource d₀ d₁ D) (movingUniversalTarget d₀ d₁ D)
      (movingUniversalMatrix d₀ d₁ D) q j)

/-- The source's actual closed reduct is compared to independent prescribed primitive values. -/
def movingSourceFixedGenerator : UnboundedPrimitiveCoefficientIndex ρ →
    MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts
  | .inl ⟨f, j, ν⟩ => coeff ν (fixedTotalResidual D.sourceNames.val D.sourceRanks
      (movingUniversalSource d₀ d₁ D) (D.data.baseChange (algebraMap R _)) f j)
  | .inr ⟨q, j, ν⟩ => coeff ν (fixedQuantityResidual D.sourceNames.val D.sourceRanks
      (movingUniversalSource d₀ d₁ D) (D.data.baseChange (algebraMap R _)) q j)

/-- The target fixed values use the same independently given common data and rank. -/
def movingTargetFixedGenerator : UnboundedPrimitiveCoefficientIndex ρ →
    MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts
  | .inl ⟨f, j, ν⟩ => coeff ν (fixedTotalResidual D.targetNames.val D.targetRanks
      (movingUniversalTarget d₀ d₁ D) (D.data.baseChange (algebraMap R _)) f j)
  | .inr ⟨q, j, ν⟩ => coeff ν (fixedQuantityResidual D.targetNames.val D.targetRanks
      (movingUniversalTarget d₀ d₁ D) (D.data.baseChange (algebraMap R _)) q j)

/-- The complete defining family; no Lawful universal model is an input. -/
def movingResidualGenerator : MovingResidualIndex E₀ E₁ (i := i) (m := m) (n := n) (ρ := ρ) →
    MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts
  | .inl v => movingSourceLawGenerator E₀ E₁ d₀ d₁ D v
  | .inr (.inl v) => movingTargetLawGenerator E₀ E₁ d₀ d₁ D v
  | .inr (.inr (.inl v)) => movingPreservationGenerator E₀ E₁ d₀ d₁ D v
  | .inr (.inr (.inr (.inl v))) => movingSourceFixedGenerator E₀ E₁ d₀ d₁ D v
  | .inr (.inr (.inr (.inr v))) => movingTargetFixedGenerator E₀ E₁ d₀ d₁ D v

/-- The actual ideal generated by every endpoint Law, preservation and fixed-data coefficient. -/
def movingChangeIdeal : Ideal (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts) :=
  Ideal.span (Set.range (movingResidualGenerator E₀ E₁ d₀ d₁ D))

/-- The coordinate ring later used to classify all independently supplied actual semantic points. -/
abbrev MovingCoordinateRing :=
  MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts ⧸ movingChangeIdeal E₀ E₁ d₀ d₁ D

end SHIGURE.PolynomialRealizations
