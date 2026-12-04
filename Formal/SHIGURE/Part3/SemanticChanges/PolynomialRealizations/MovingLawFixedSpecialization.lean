import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingResidualIdeal
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointStructures
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.RestrictionCoefficientTransport

/-! # Actual Law and fixed-data residuals at arbitrary moving points

Specialization recovers every monomial of each actual endpoint Law and each
fixed primitive residual. The fixed natural data are transported from their
independent coefficient ring, with their original names and rank equalities.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R : Type u} [CommRing R]

/-- Two-stage scalar restriction of a raw natural structure agrees with direct
restriction along the original algebra map. -/
theorem NaturalStructure.baseChange_algebraMap
    {P S : Type u} [CommRing P] [CommRing S] [Algebra R P] [Algebra R S]
    {sig : Signature.{u}} {rank : sig.SortType → ℕ}
    (A : NaturalStructure R sig rank) (φ : P →ₐ[R] S) :
    (A.baseChange (algebraMap R P)).baseChange φ.toRingHom =
      A.baseChange (algebraMap R S) := by
  rw [NaturalStructure.baseChange_comp]
  apply congrArg (fun f : R →+* S => A.baseChange f)
  exact RingHom.ext (fun r => φ.commutes r)

variable {S : Type u} [CommRing S] [Algebra R S]
  {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial]
  [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  (φ : MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S)

omit [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial] in
/-- Every source Law coefficient specializes to the residual of the full
independent source structure of the ambient point. -/
theorem movingSourceLawGenerator_specialize (a : I₀)
    (j : Fin (m (E₀ a).result)) (ν : InputCoordinate m (E₀ a).context →₀ ℕ) :
    φ (movingSourceLawGenerator E₀ E₁ d₀ d₁ D ⟨a, j, ν⟩) =
      coeff ν ((E₀ a).residual
        ((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D) j) := by
  have h := (E₀ a).residual_coeff_baseChange
    (movingUniversalSource d₀ d₁ D) φ.toRingHom j ν
  rw [movingUniversalSource_specialize_point d₀ d₁ D φ] at h
  exact h.symm

omit [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] in
/-- The target Law is specialized independently at every output and monomial. -/
theorem movingTargetLawGenerator_specialize (a : I₁)
    (j : Fin (n (E₁ a).result)) (ν : InputCoordinate n (E₁ a).context →₀ ℕ) :
    φ (movingTargetLawGenerator E₀ E₁ d₀ d₁ D ⟨a, j, ν⟩) =
      coeff ν ((E₁ a).residual
        ((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D) j) := by
  have h := (E₁ a).residual_coeff_baseChange
    (movingUniversalTarget d₀ d₁ D) φ.toRingHom j ν
  rw [movingUniversalTarget_specialize_point d₀ d₁ D φ] at h
  exact h.symm

omit [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial] in
/-- A source total generator specializes to the actual fixed residual with
the original source names, rank equalities and independently given fixed data. -/
theorem movingSourceFixedTotalGenerator_specialize (f : K.Total)
    (j : Fin (ρ (K.totalArity f).output))
    (ν : InputCoordinate ρ (K.totalArity f).inputs →₀ ℕ) :
    φ (movingSourceFixedGenerator E₀ E₁ d₀ d₁ D (.inl ⟨f, j, ν⟩)) =
      coeff ν (fixedTotalResidual D.sourceNames.val D.sourceRanks
        ((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D)
        (D.data.baseChange (algebraMap R S)) f j) := by
  have h := fixedTotalResidual_coeff_baseChange D.sourceNames.val D.sourceRanks
    (movingUniversalSource d₀ d₁ D)
    (D.data.baseChange (algebraMap R (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)))
    φ.toRingHom f j ν
  rw [movingUniversalSource_specialize_point d₀ d₁ D φ,
    NaturalStructure.baseChange_algebraMap D.data φ] at h
  exact h.symm

omit [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial] in
/-- Source quantity generators retain their full typed input and value output. -/
theorem movingSourceFixedQuantityGenerator_specialize (q : K.Quantity)
    (j : Fin (ρ (K.quantityArity q).output))
    (ν : InputCoordinate ρ (K.quantityArity q).inputs →₀ ℕ) :
    φ (movingSourceFixedGenerator E₀ E₁ d₀ d₁ D (.inr ⟨q, j, ν⟩)) =
      coeff ν (fixedQuantityResidual D.sourceNames.val D.sourceRanks
        ((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D)
        (D.data.baseChange (algebraMap R S)) q j) := by
  have h := fixedQuantityResidual_coeff_baseChange D.sourceNames.val D.sourceRanks
    (movingUniversalSource d₀ d₁ D)
    (D.data.baseChange (algebraMap R (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)))
    φ.toRingHom q j ν
  rw [movingUniversalSource_specialize_point d₀ d₁ D φ,
    NaturalStructure.baseChange_algebraMap D.data φ] at h
  exact h.symm

omit [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] in
/-- Target total generators use the actual target inclusion and target ranks. -/
theorem movingTargetFixedTotalGenerator_specialize (f : K.Total)
    (j : Fin (ρ (K.totalArity f).output))
    (ν : InputCoordinate ρ (K.totalArity f).inputs →₀ ℕ) :
    φ (movingTargetFixedGenerator E₀ E₁ d₀ d₁ D (.inl ⟨f, j, ν⟩)) =
      coeff ν (fixedTotalResidual D.targetNames.val D.targetRanks
        ((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D)
        (D.data.baseChange (algebraMap R S)) f j) := by
  have h := fixedTotalResidual_coeff_baseChange D.targetNames.val D.targetRanks
    (movingUniversalTarget d₀ d₁ D)
    (D.data.baseChange (algebraMap R (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)))
    φ.toRingHom f j ν
  rw [movingUniversalTarget_specialize_point d₀ d₁ D φ,
    NaturalStructure.baseChange_algebraMap D.data φ] at h
  exact h.symm

omit [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] in
/-- Target quantity generators compare the full raw target with the same
independently prescribed fixed primitive values. -/
theorem movingTargetFixedQuantityGenerator_specialize (q : K.Quantity)
    (j : Fin (ρ (K.quantityArity q).output))
    (ν : InputCoordinate ρ (K.quantityArity q).inputs →₀ ℕ) :
    φ (movingTargetFixedGenerator E₀ E₁ d₀ d₁ D (.inr ⟨q, j, ν⟩)) =
      coeff ν (fixedQuantityResidual D.targetNames.val D.targetRanks
        ((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D)
        (D.data.baseChange (algebraMap R S)) q j) := by
  have h := fixedQuantityResidual_coeff_baseChange D.targetNames.val D.targetRanks
    (movingUniversalTarget d₀ d₁ D)
    (D.data.baseChange (algebraMap R (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)))
    φ.toRingHom q j ν
  rw [movingUniversalTarget_specialize_point d₀ d₁ D φ,
    NaturalStructure.baseChange_algebraMap D.data φ] at h
  exact h.symm

omit [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial] in
/-- All source fixed generators vanish exactly at the independent fixed reduct. -/
theorem movingSourceFixedGenerator_zero_iff :
    (∀ v, φ (movingSourceFixedGenerator E₀ E₁ d₀ d₁ D v) = 0) ↔
      FixedPolynomialReduct D.sourceNames.val D.sourceRanks
        ((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D)
        (D.data.baseChange (algebraMap R S)) := by
  constructor
  · intro h
    constructor
    · intro f j ν
      exact (movingSourceFixedTotalGenerator_specialize E₀ E₁ d₀ d₁ D φ f j ν).symm.trans
        (h (.inl ⟨f, j, ν⟩))
    · intro q j ν
      exact (movingSourceFixedQuantityGenerator_specialize E₀ E₁ d₀ d₁ D φ q j ν).symm.trans
        (h (.inr ⟨q, j, ν⟩))
  · rintro ⟨ht, hq⟩ (⟨f, j, ν⟩ | ⟨q, j, ν⟩)
    · exact (movingSourceFixedTotalGenerator_specialize E₀ E₁ d₀ d₁ D φ f j ν).trans
        (ht f j ν)
    · exact (movingSourceFixedQuantityGenerator_specialize E₀ E₁ d₀ d₁ D φ q j ν).trans
        (hq q j ν)

omit [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] in
/-- The target fixed-generator locus is independently the actual target fixed reduct. -/
theorem movingTargetFixedGenerator_zero_iff :
    (∀ v, φ (movingTargetFixedGenerator E₀ E₁ d₀ d₁ D v) = 0) ↔
      FixedPolynomialReduct D.targetNames.val D.targetRanks
        ((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D)
        (D.data.baseChange (algebraMap R S)) := by
  constructor
  · intro h
    constructor
    · intro f j ν
      exact (movingTargetFixedTotalGenerator_specialize E₀ E₁ d₀ d₁ D φ f j ν).symm.trans
        (h (.inl ⟨f, j, ν⟩))
    · intro q j ν
      exact (movingTargetFixedQuantityGenerator_specialize E₀ E₁ d₀ d₁ D φ q j ν).symm.trans
        (h (.inr ⟨q, j, ν⟩))
  · rintro ⟨ht, hq⟩ (⟨f, j, ν⟩ | ⟨q, j, ν⟩)
    · exact (movingTargetFixedTotalGenerator_specialize E₀ E₁ d₀ d₁ D φ f j ν).trans
        (ht f j ν)
    · exact (movingTargetFixedQuantityGenerator_specialize E₀ E₁ d₀ d₁ D φ q j ν).trans
        (hq q j ν)

end SHIGURE.PolynomialRealizations
