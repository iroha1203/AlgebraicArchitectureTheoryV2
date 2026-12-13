import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearMatrixBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearResidualSpecialization
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearHomQuotientPoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearHomCoordinatePoints

/-! # Actual universal-ideal points and finite-field false positives

The nonlinear integer model has an identity quotient point and excludes its
state-doubling ambient point. Over F₂, agreement on base-field inputs still
does not kill the universal ideal: the all-algebra condition is essential.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

/-- For total polynomial models with matching fixed ranks, specialize Theorem 7.8 to test residual
vanishing over the base ring. -/
private theorem residualIdeal_aeval_iff {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
    [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
    [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
    {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
    (i : Interpretation T₀ T₁) (A : NaturalModel R T₀ m) (B : NaturalModel R T₁ n)
    (fixed : Set T₀.signature.SortType) (ranks : ∀ s ∈ fixed, n (i.onSort s) = m s)
    (x : UniversalMatrixVariable i.onSort m n fixed → R) :
    linearHomResidualIdeal i A B fixed ranks ≤ RingHom.ker (aeval x).toRingHom ↔
      LinearPreservesAll i A B (universalFixedFamilyEquiv (R := R) fixed ranks R x).val := by
  rw [linearHomResidualIdeal_le_ker_iff_preserves]
  change LinearPreservesAll i (A.baseChange (RingHom.id R)) (B.baseChange (RingHom.id R))
    (universalMatrixEvaluation (R := R) fixed ranks R x).toNatural ↔ _
  rw [NaturalModel.baseChange_id, NaturalModel.baseChange_id, universalFixedFamilyEquiv_val]

namespace LinearHomResidualExamples

open ActualModelExamples LinearPrimitiveBasicExamples FixedLinearPrimitiveExamples
  UniversalLinearMatrixBasicExamples

/-- Identity really kills every generator of the actual universal preservation ideal. -/
theorem identityPoint_kills_ideal :
    linearHomResidualIdeal (Interpretation.identity theory) model model fixedSorts fixedRanks ≤
      RingHom.ker (aeval identityPoint).toRingHom :=
  (residualIdeal_aeval_iff _ _ _ _ _ _).2 identityPoint_preserves

/-- A genuine point of the quotient is constructed from the independently supplied identity. -/
def identityQuotientPoint :
    LinearHomCoordinateRing (Interpretation.identity theory) model model fixedSorts fixedRanks →ₐ[ℤ] ℤ :=
  Ideal.Quotient.liftₐ _ (aeval identityPoint) (fun _ hp => identityPoint_kills_ideal hp)

/-- Its complete ambient evaluation is the original identity assignment, not a chosen subfamily. -/
theorem identityQuotientPoint_ambient :
    identityQuotientPoint.comp
      (Ideal.Quotient.mkₐ ℤ (linearHomResidualIdeal (Interpretation.identity theory)
        model model fixedSorts fixedRanks)) = aeval identityPoint :=
  Ideal.Quotient.liftₐ_comp _ _ _

/-- The quotient-point correspondence recovers the independent identity at every test algebra. -/
theorem identityQuotientPoint_recovers :
    (linearHomPointEquiv (Interpretation.identity theory) model model fixedSorts fixedRanks
      ℤ identityQuotientPoint).val.val = identityChange.val := by
  rw [linearHomPointEquiv_val, identityQuotientPoint_ambient]
  exact identityPoint_recovers

/-- The recovered actual Part I model arrow is identity on every original carrier. -/
theorem identityQuotientPoint_modelHom_apply (S : Type) [CommRing S] [Algebra ℤ S]
    (s : SortName) (x : Fin 1 → S) :
    (((linearHomPointEquiv (Interpretation.identity theory) model model fixedSorts fixedRanks
      ℤ identityQuotientPoint).val).toModelHom S).hom.onSort s x = x := by
  rw [NaturalLinearPrimitiveChange.toModelHom_apply, identityQuotientPoint_recovers]
  rfl

/-- Fixing the shared sorts does not make state doubling a quotient point. -/
theorem doublingPoint_not_kills_ideal :
    ¬ linearHomResidualIdeal (Interpretation.identity theory) model model fixedSorts fixedRanks ≤
      RingHom.ker (aeval doublingPoint).toRingHom := by
  intro h
  exact doublingPoint_not_preserves ((residualIdeal_aeval_iff _ _ _ _ _ _).1 h)

/-- No quotient map has the state-doubling assignment as its complete ambient evaluation. -/
theorem doublingPoint_no_quotient_lift :
    ¬ ∃ f : LinearHomCoordinateRing (Interpretation.identity theory) model model
        fixedSorts fixedRanks →ₐ[ℤ] ℤ,
      f.comp (Ideal.Quotient.mkₐ ℤ (linearHomResidualIdeal (Interpretation.identity theory)
        model model fixedSorts fixedRanks)) = aeval doublingPoint := by
  rintro ⟨f, hf⟩
  have h := (linearHomQuotientPointEquiv (Interpretation.identity theory) model model
    fixedSorts fixedRanks ℤ f).property
  change linearHomResidualIdeal _ _ _ _ _ ≤ RingHom.ker
    (f.comp (Ideal.Quotient.mkₐ ℤ _)).toRingHom at h
  rw [hf] at h
  exact doublingPoint_not_kills_ideal h

end LinearHomResidualExamples

namespace LinearHomFiniteFieldExamples

open LinearChangeExamples

/-- No shared sort is required in this unary finite-field example. -/
def fixedSorts : Set unaryTheory.signature.SortType := ∅

/-- The shared-rank condition is vacuous; both independently chosen ranks are one. -/
def fixedRanks : ∀ s ∈ fixedSorts,
    (fun _ : unaryTheory.signature.SortType => 1) ((Interpretation.identity unaryTheory).onSort s) =
      (fun _ : unaryTheory.signature.SortType => 1) s := fun _ _ => rfl

/-- The original identity family defines a genuine assignment of the variable matrix entries. -/
def identityPoint : UniversalMatrixVariable (Interpretation.identity unaryTheory).onSort
    (fun _ => 1) (fun _ => 1) fixedSorts → ZMod 2 :=
  (universalFixedFamilyEquiv (R := ZMod 2) fixedSorts fixedRanks (ZMod 2)).symm
    ⟨identityLinearStateFamily (ZMod 2) _, fun _ _ _ _ hs => False.elim hs⟩

/-- The matrix-space roundtrip recovers the original all-algebra identity family. -/
theorem identityPoint_recovers :
    (universalFixedFamilyEquiv (R := ZMod 2) fixedSorts fixedRanks (ZMod 2) identityPoint).val =
      identityLinearStateFamily (ZMod 2) (fun _ => 1) :=
  congrArg Subtype.val ((universalFixedFamilyEquiv (R := ZMod 2) fixedSorts fixedRanks (ZMod 2)).apply_symm_apply _)

/-- This family does preserve the original primitive at every input of the base field. -/
theorem identityPoint_preserves_baseField : SemanticChanges.PrimitivePreserves
    (Interpretation.identity unaryTheory) (squareModel.evaluate (ZMod 2))
    (identityModel.evaluate (ZMod 2))
    ((universalFixedFamilyEquiv (R := ZMod 2) fixedSorts fixedRanks (ZMod 2) identityPoint).val.app (ZMod 2)) := by
  rw [identityPoint_recovers]
  exact identity_preserves_baseField

/-- Nevertheless the universal ideal detects the nonzero polynomial-input residual. -/
theorem identityPoint_not_kills_ideal :
    ¬ linearHomResidualIdeal (Interpretation.identity unaryTheory) squareModel identityModel
        fixedSorts fixedRanks ≤ RingHom.ker (aeval identityPoint).toRingHom := by
  intro h
  have preserves := (residualIdeal_aeval_iff (Interpretation.identity unaryTheory)
    squareModel identityModel fixedSorts fixedRanks identityPoint).1 h
  apply identity_not_preserves_all
  exact identityPoint_recovers ▸ preserves

/-- The base-field false positive cannot descend to the actual universal quotient. -/
theorem identityPoint_no_quotient_lift :
    ¬ ∃ f : LinearHomCoordinateRing (Interpretation.identity unaryTheory) squareModel identityModel
        fixedSorts fixedRanks →ₐ[ZMod 2] ZMod 2,
      f.comp (Ideal.Quotient.mkₐ (ZMod 2) (linearHomResidualIdeal
        (Interpretation.identity unaryTheory) squareModel identityModel fixedSorts fixedRanks)) =
          aeval identityPoint := by
  rintro ⟨f, hf⟩
  have h := (linearHomQuotientPointEquiv (Interpretation.identity unaryTheory)
    squareModel identityModel fixedSorts fixedRanks (ZMod 2) f).property
  change linearHomResidualIdeal _ _ _ _ _ ≤ RingHom.ker
    (f.comp (Ideal.Quotient.mkₐ (ZMod 2) _)).toRingHom at h
  rw [hf] at h
  exact identityPoint_not_kills_ideal h

end LinearHomFiniteFieldExamples

end SHIGURE.PolynomialRealizations
