import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingFixedData
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearMatrixTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearPrimitiveChanges

/-! # One polynomial ambient for both endpoints and their fixed linear comparison

Primitive coefficient variables at both endpoints and variable H entries are
independent. Fixed H components are specified identities. No endpoint Law is
assumed on the universal raw structures; its coefficients are constrained later.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {T₀ T₁ : Theory.{u}}

/-- All endpoint primitive coefficients and all variable comparison entries. -/
abbrev MovingPrimitiveVariable (i : Interpretation T₀ T₁)
    (m : T₀.signature.SortType → ℕ) (n : T₁.signature.SortType → ℕ)
    (d₀ : PrimitiveDegreeBounds T₀.signature) (d₁ : PrimitiveDegreeBounds T₁.signature)
    (fixed : Set T₀.signature.SortType) :=
  BoundedPrimitiveCoefficientIndex m d₀ ⊕
    (BoundedPrimitiveCoefficientIndex n d₁ ⊕ UniversalMatrixVariable i.onSort m n fixed)

/-- The actual common coefficient ring, before any residual is imposed. -/
abbrev MovingPrimitiveRing (R : Type u) [CommRing R] (i : Interpretation T₀ T₁)
    (m : T₀.signature.SortType → ℕ) (n : T₁.signature.SortType → ℕ)
    (d₀ : PrimitiveDegreeBounds T₀.signature) (d₁ : PrimitiveDegreeBounds T₁.signature)
    (fixed : Set T₀.signature.SortType) :=
  MvPolynomial (MovingPrimitiveVariable i m n d₀ d₁ fixed) R

variable {R : Type u} [CommRing R] {i : Interpretation T₀ T₁}
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  {K : Signature.{u}} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds T₀.signature) (d₁ : PrimitiveDegreeBounds T₁.signature)
  (D : MovingFixedData R i m n K ρ)

/-- The raw source has every bounded coefficient as its own indeterminate. -/
def movingUniversalSource :
    NaturalStructure (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts) T₀.signature m :=
  (boundedCoefficientStructure d₀ (fun c => X (.inl c))).toNatural

/-- The independently varying raw target has a disjoint family of indeterminates. -/
def movingUniversalTarget :
    NaturalStructure (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts) T₁.signature n :=
  (boundedCoefficientStructure d₁ (fun c => X (.inr (.inl c)))).toNatural

/-- The original universal fixed matrix, renamed into the common endpoint ambient. -/
def movingUniversalMatrix :
    StateMatrices (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts) i.onSort m n :=
  (universalStateMatrix (R := R) D.fixedSorts D.fixedRanks).map
    (rename (fun h => Sum.inr (Sum.inr h))).toRingHom

/-- Degree extraction after semantic assembly returns the original bounded coefficients. -/
theorem CoefficientStructure.toNatural_hasDegreeBounds {sig : Signature.{u}}
    {r : sig.SortType → ℕ} (C : CoefficientStructure R sig r)
    (d : PrimitiveDegreeBounds sig) (h : C.HasDegreeBounds d) :
    C.toNatural.HasDegreeBounds d := by
  change C.toNatural.coefficients.HasDegreeBounds d
  rw [CoefficientStructure.coefficients_toNatural]
  exact h

/-- The universal source satisfies its assigned primitive bounds before any Law is imposed. -/
theorem movingUniversalSource_hasDegreeBounds :
    (movingUniversalSource d₀ d₁ D).HasDegreeBounds d₀ :=
  CoefficientStructure.toNatural_hasDegreeBounds _ d₀
    (boundedCoefficientStructure_hasDegreeBounds d₀ _)

/-- The independent universal target has its own assigned bounds. -/
theorem movingUniversalTarget_hasDegreeBounds :
    (movingUniversalTarget d₀ d₁ D).HasDegreeBounds d₁ :=
  CoefficientStructure.toNatural_hasDegreeBounds _ d₁
    (boundedCoefficientStructure_hasDegreeBounds d₁ _)

/-- Shared H components are already identities in the full common coefficient ring. -/
theorem movingUniversalMatrix_fixed :
    fixedMatrices D.fixedSorts D.fixedRanks (movingUniversalMatrix d₀ d₁ D) :=
  fixedMatrices_map D.fixedSorts D.fixedRanks _ _
    (universalStateMatrix_fixed D.fixedSorts D.fixedRanks)

/-- A free point consists of two independent bounded arrays and every fixed-component matrix. -/
abbrev MovingRawPoint (S : Type u) [CommRing S] :=
  (BoundedPrimitiveCoefficientIndex m d₀ → S) ×
    (BoundedPrimitiveCoefficientIndex n d₁ → S) ×
      {M : StateMatrices S i.onSort m n // fixedMatrices D.fixedSorts D.fixedRanks M}

end SHIGURE.PolynomialRealizations
