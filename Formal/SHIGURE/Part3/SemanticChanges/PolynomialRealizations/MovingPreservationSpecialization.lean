import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingResidualIdeal
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointStructures
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearCriterion
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearTransport

/-! # Specializing all actual translated preservation equations

Every algebra point specializes the full preservation coefficient family to
the actual translated Part I equations between its independent source and
target structures and its entire fixed matrix. The coefficient criterion
then identifies their common zero locus with preservation on every algebra.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial SemanticChanges

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  (φ : MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S)

/-- Each total-operation generator specializes to the same actual translated
residual, with its original output coordinate and arbitrary monomial. -/
theorem movingPreservationGenerator_total_specialize
    (f : sig₀.Total) (j : Fin (n (i.onSort (sig₀.totalArity f).output)))
    (ν : InputCoordinate m (sig₀.totalArity f).inputs →₀ ℕ) :
    φ (movingPreservationGenerator E₀ E₁ d₀ d₁ D (.inl ⟨f, j, ν⟩)) =
      coeff ν (totalStructureLinearResidual i
        ((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D)
        ((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D)
        (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val f j) := by
  have h := totalStructureLinearResidual_coeff_baseChange i
    (movingUniversalSource d₀ d₁ D) (movingUniversalTarget d₀ d₁ D)
    (movingUniversalMatrix d₀ d₁ D) φ.toRingHom f j ν
  rw [movingUniversalSource_specialize_point d₀ d₁ D φ,
    movingUniversalTarget_specialize_point d₀ d₁ D φ,
    ← movingAmbientPointEquiv_matrix d₀ d₁ D S φ] at h
  exact h.symm

/-- Quantity generators retain the translated quantity term and every one of
its typed input monomials under the same simultaneous specialization. -/
theorem movingPreservationGenerator_quantity_specialize
    (q : sig₀.Quantity) (j : Fin (n (i.onSort (sig₀.quantityArity q).output)))
    (ν : InputCoordinate m (sig₀.quantityArity q).inputs →₀ ℕ) :
    φ (movingPreservationGenerator E₀ E₁ d₀ d₁ D (.inr ⟨q, j, ν⟩)) =
      coeff ν (quantityStructureLinearResidual i
        ((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D)
        ((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D)
        (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val q j) := by
  have h := quantityStructureLinearResidual_coeff_baseChange i
    (movingUniversalSource d₀ d₁ D) (movingUniversalTarget d₀ d₁ D)
    (movingUniversalMatrix d₀ d₁ D) φ.toRingHom q j ν
  rw [movingUniversalSource_specialize_point d₀ d₁ D φ,
    movingUniversalTarget_specialize_point d₀ d₁ D φ,
    ← movingAmbientPointEquiv_matrix d₀ d₁ D S φ] at h
  exact h.symm

variable [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial]

/-- Vanishing of the full preservation family is equivalent to actual
translated primitive preservation over every coefficient algebra. -/
theorem movingPreservationGenerator_zero_iff :
    (∀ v, φ (movingPreservationGenerator E₀ E₁ d₀ d₁ D v) = 0) ↔
      StructureLinearPreservesAll i
        ((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D)
        ((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D)
        (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val.toNatural := by
  rw [structureLinearPreservesAll_iff_coeff_zero]
  constructor
  · intro h
    constructor
    · intro f j ν
      exact (movingPreservationGenerator_total_specialize E₀ E₁ d₀ d₁ D φ f j ν).symm.trans
        (h (.inl ⟨f, j, ν⟩))
    · intro q j ν
      exact (movingPreservationGenerator_quantity_specialize E₀ E₁ d₀ d₁ D φ q j ν).symm.trans
        (h (.inr ⟨q, j, ν⟩))
  · rintro ⟨ht, hq⟩ v
    rcases v with ⟨f, j, ν⟩ | ⟨q, j, ν⟩
    · exact (movingPreservationGenerator_total_specialize E₀ E₁ d₀ d₁ D φ f j ν).trans
        (ht f j ν)
    · exact (movingPreservationGenerator_quantity_specialize E₀ E₁ d₀ d₁ D φ q j ν).trans
        (hq q j ν)

end SHIGURE.PolynomialRealizations
