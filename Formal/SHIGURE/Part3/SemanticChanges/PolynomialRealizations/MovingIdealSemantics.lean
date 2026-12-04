import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingIdealKernel
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingLawFixedSpecialization
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPreservationSpecialization

/-! # The combined ideal is exactly the original independent semantic conditions

At every ambient algebra point, endpoint Laws, actual translated preservation
and both prescribed closed reducts are recovered in both directions. The
semantic tests range over every algebra over the test ring. No universal raw
structure is presumed Lawful, and no coefficient truncation is used.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  (φ : MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S)

omit [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial] in
/-- Source generator vanishing is precisely the original source Law at every S-algebra. -/
theorem movingSourceLawGenerator_zero_iff :
    (∀ v, φ (movingSourceLawGenerator E₀ E₁ d₀ d₁ D v) = 0) ↔
      ∀ (U : Type u) [CommRing U] [Algebra S U],
        (equationTheory E₀).Holds
          (((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D).toStructure U) := by
  rw [equationTheory_holds_all_iff_coeff_zero]
  constructor
  · intro h a j ν
    exact (movingSourceLawGenerator_specialize E₀ E₁ d₀ d₁ D φ a j ν).symm.trans
      (h ⟨a, j, ν⟩)
  · intro h ⟨a, j, ν⟩
    exact (movingSourceLawGenerator_specialize E₀ E₁ d₀ d₁ D φ a j ν).trans (h a j ν)

omit [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] in
/-- The target's independent Laws are imposed at every S-algebra as well. -/
theorem movingTargetLawGenerator_zero_iff :
    (∀ v, φ (movingTargetLawGenerator E₀ E₁ d₀ d₁ D v) = 0) ↔
      ∀ (U : Type u) [CommRing U] [Algebra S U],
        (equationTheory E₁).Holds
          (((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D).toStructure U) := by
  rw [equationTheory_holds_all_iff_coeff_zero]
  constructor
  · intro h a j ν
    exact (movingTargetLawGenerator_specialize E₀ E₁ d₀ d₁ D φ a j ν).symm.trans
      (h ⟨a, j, ν⟩)
  · intro h ⟨a, j, ν⟩
    exact (movingTargetLawGenerator_specialize E₀ E₁ d₀ d₁ D φ a j ν).trans (h a j ν)

/-- The whole ideal cuts out both Laws, original primitive preservation and both independent fixed data. -/
theorem movingChangeIdeal_le_ker_iff_semantics :
    movingChangeIdeal E₀ E₁ d₀ d₁ D ≤ RingHom.ker φ.toRingHom ↔
      (∀ (U : Type u) [CommRing U] [Algebra S U], (equationTheory E₀).Holds
        (((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D).toStructure U)) ∧
      (∀ (U : Type u) [CommRing U] [Algebra S U], (equationTheory E₁).Holds
        (((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D).toStructure U)) ∧
      StructureLinearPreservesAll i
        ((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D)
        ((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D)
        (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val.toNatural ∧
      FixedPolynomialReduct D.sourceNames.val D.sourceRanks
        ((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D)
        (D.data.baseChange (algebraMap R S)) ∧
      FixedPolynomialReduct D.targetNames.val D.targetRanks
        ((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D)
        (D.data.baseChange (algebraMap R S)) := by
  exact (movingChangeIdeal_le_ker_iff_coefficients E₀ E₁ d₀ d₁ D φ.toRingHom).trans
    (and_congr (movingSourceLawGenerator_zero_iff E₀ E₁ d₀ d₁ D φ)
      (and_congr (movingTargetLawGenerator_zero_iff E₀ E₁ d₀ d₁ D φ)
        (and_congr (movingPreservationGenerator_zero_iff E₀ E₁ d₀ d₁ D φ)
          (and_congr (movingSourceFixedGenerator_zero_iff E₀ E₁ d₀ d₁ D φ)
            (movingTargetFixedGenerator_zero_iff E₀ E₁ d₀ d₁ D φ)))))

/-- The coefficient ideal tests the actual Part I reducts on all S-algebras.
Emptiness of the fixed vocabulary is derived from its closed source inclusion. -/
theorem movingChangeIdeal_le_ker_iff_actual :
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    movingChangeIdeal E₀ E₁ d₀ d₁ D ≤ RingHom.ker φ.toRingHom ↔
      (∀ (U : Type u) [CommRing U] [Algebra S U], (equationTheory E₀).Holds
        (((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D).toStructure U)) ∧
      (∀ (U : Type u) [CommRing U] [Algebra S U], (equationTheory E₁).Holds
        (((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D).toStructure U)) ∧
      StructureLinearPreservesAll i
        ((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D)
        ((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D)
        (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val.toNatural ∧
      (∀ (U : Type u) [CommRing U] [Algebra S U], D.sourceNames.val.restrict
        (((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D).toStructure U) =
          (D.data.baseChange (algebraMap R S)).toStructure U) ∧
      (∀ (U : Type u) [CommRing U] [Algebra S U], D.targetNames.val.restrict
        (((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D).toStructure U) =
          (D.data.baseChange (algebraMap R S)).toStructure U) := by
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  rw [movingChangeIdeal_le_ker_iff_semantics,
    fixedPolynomialReduct_iff_actual_reduct, fixedPolynomialReduct_iff_actual_reduct]

end SHIGURE.PolynomialRealizations
