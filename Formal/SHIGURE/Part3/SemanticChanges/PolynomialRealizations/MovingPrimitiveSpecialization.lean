import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPrimitiveAmbient
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveReadout

/-! # Arbitrary specialization of both moving primitive endpoints

Every algebra point of the common polynomial ambient simultaneously specializes
both independent bounded primitive families and the fixed-component comparison.
The endpoint comparison is equality of independently base-changed natural
structures, and therefore controls their actual primitives on every test algebra.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Assembly and independent semantic coefficient change agree for every typed
bounded family, before imposing any endpoint Law. -/
theorem boundedCoefficientStructure_toNatural_baseChange
    {sig : Signature.{u}} {rank : sig.SortType → ℕ}
    (d : PrimitiveDegreeBounds sig)
    (c : BoundedPrimitiveCoefficientIndex rank d → R) (f : R →+* S) :
    (boundedCoefficientStructure d c).toNatural.baseChange f =
      (boundedCoefficientStructure d (fun v => f (c v))).toNatural := by
  exact (CoefficientStructure.toNatural_map _ f).symm.trans
    (congrArg CoefficientStructure.toNatural (boundedCoefficientStructure_map d f c).symm)

variable {T₀ T₁ : Theory.{u}} {i : Interpretation T₀ T₁}
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  {K : Signature.{u}} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds T₀.signature) (d₁ : PrimitiveDegreeBounds T₁.signature)
  (D : MovingFixedData R i m n K ρ) [Algebra R S]
  (φ : MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S)

/-- An arbitrary algebra point specializes every source primitive through its
own source coefficient coordinates. -/
theorem movingUniversalSource_specialize :
    (movingUniversalSource d₀ d₁ D).baseChange φ.toRingHom =
      (boundedCoefficientStructure d₀ (fun c => φ (X (.inl c)))).toNatural :=
  boundedCoefficientStructure_toNatural_baseChange d₀ _ φ.toRingHom

/-- The same algebra point independently specializes every target primitive
through the disjoint target coordinates. -/
theorem movingUniversalTarget_specialize :
    (movingUniversalTarget d₀ d₁ D).baseChange φ.toRingHom =
      (boundedCoefficientStructure d₁ (fun c => φ (X (.inr (.inl c))))).toNatural :=
  boundedCoefficientStructure_toNatural_baseChange d₁ _ φ.toRingHom

/-- Generic extraction of the specialized source returns the actual bounded
polynomial presentation with its original typed inputs and outputs. -/
theorem movingUniversalSource_specialize_coefficients :
    ((movingUniversalSource d₀ d₁ D).baseChange φ.toRingHom).coefficients =
      boundedCoefficientStructure d₀ (fun c => φ (X (.inl c))) := by
  rw [movingUniversalSource_specialize, CoefficientStructure.coefficients_toNatural]

/-- Target extraction reads exactly the independent target bounded presentation. -/
theorem movingUniversalTarget_specialize_coefficients :
    ((movingUniversalTarget d₀ d₁ D).baseChange φ.toRingHom).coefficients =
      boundedCoefficientStructure d₁ (fun c => φ (X (.inr (.inl c)))) := by
  rw [movingUniversalTarget_specialize, CoefficientStructure.coefficients_toNatural]

/-- Each specialized comparison entry is the universal fixed-matrix evaluator
at the algebra point's own H variables, including all fixed identity entries. -/
theorem movingUniversalMatrix_specialize :
    (movingUniversalMatrix d₀ d₁ D).map φ.toRingHom =
      universalMatrixEvaluation (R := R) D.fixedSorts D.fixedRanks S
        (fun h => φ (X (.inr (.inr h)))) := by
  classical
  funext s a b
  change φ (rename (fun h => Sum.inr (Sum.inr h))
    (universalStateMatrix (R := R) D.fixedSorts D.fixedRanks s a b)) = _
  by_cases hs : s ∈ D.fixedSorts
  · rw [universalStateMatrix_mem D.fixedSorts D.fixedRanks s hs,
      universalMatrixEvaluation_mem (R := R) D.fixedSorts D.fixedRanks S _ s hs]
    split_ifs <;> simp only [map_one, map_zero]
  · rw [universalStateMatrix_not_mem D.fixedSorts D.fixedRanks s hs,
      universalMatrixEvaluation_not_mem (R := R) D.fixedSorts D.fixedRanks S _ s hs]
    rw [rename_X]

/-- The matrix specialization is the forward map of the full fixed matrix
correspondence, rather than merely an equality at the variable sorts. -/
theorem movingUniversalMatrix_specialize_assignment :
    (movingUniversalMatrix d₀ d₁ D).map φ.toRingHom =
      (matrixAssignmentEquiv (R := R) D.fixedSorts D.fixedRanks S
        (fun h => φ (X (.inr (.inr h))))).val :=
  movingUniversalMatrix_specialize d₀ d₁ D φ

/-- The semantic comparison after specialization is the entire independent
natural linear family attached to the specialized fixed matrix. -/
theorem movingUniversalMatrix_specialize_toNatural :
    ((movingUniversalMatrix d₀ d₁ D).map φ.toRingHom).toNatural =
      (universalFixedFamilyEquiv (R := R) D.fixedSorts D.fixedRanks S
        (fun h => φ (X (.inr (.inr h))))).val := by
  rw [universalFixedFamilyEquiv_val, movingUniversalMatrix_specialize]

section ActualPrimitives

variable (U : Type u) [CommRing U] [Algebra S U]

/-- Every actual source total-operation coordinate evaluates its specialized
bounded polynomial on every coefficient algebra. -/
theorem movingUniversalSource_specialize_total_aeval
    [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
    (f : T₀.signature.Total)
    (xs : Assignment (fun s => Fin (m s) → U) (T₀.signature.totalArity f).inputs)
    (j : Fin (m (T₀.signature.totalArity f).output)) :
    (((movingUniversalSource d₀ d₁ D).baseChange φ.toRingHom).toStructure U).total f xs j =
      aeval (assignmentCoordinatesEquiv m U _ xs)
        ((boundedCoefficientStructure d₀ (fun c => φ (X (.inl c)))).total f j) := by
  rw [NaturalStructure.toStructure_total_aeval, movingUniversalSource_specialize_coefficients]

/-- Every actual source quantity evaluates the same specialization with its
own typed quantity inputs and value-sort output coordinate. -/
theorem movingUniversalSource_specialize_quantity_aeval
    [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
    (q : T₀.signature.Quantity)
    (xs : Assignment (fun s => Fin (m s) → U) (T₀.signature.quantityArity q).inputs)
    (j : Fin (m (T₀.signature.quantityArity q).output)) :
    (((movingUniversalSource d₀ d₁ D).baseChange φ.toRingHom).toStructure U).quantity q xs j =
      aeval (assignmentCoordinatesEquiv m U _ xs)
        ((boundedCoefficientStructure d₀ (fun c => φ (X (.inl c)))).quantity q j) := by
  rw [NaturalStructure.toStructure_quantity_aeval, movingUniversalSource_specialize_coefficients]

/-- Independently specialized target total operations retain their complete
actual typed arities on every test algebra. -/
theorem movingUniversalTarget_specialize_total_aeval
    [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
    (f : T₁.signature.Total)
    (xs : Assignment (fun s => Fin (n s) → U) (T₁.signature.totalArity f).inputs)
    (j : Fin (n (T₁.signature.totalArity f).output)) :
    (((movingUniversalTarget d₀ d₁ D).baseChange φ.toRingHom).toStructure U).total f xs j =
      aeval (assignmentCoordinatesEquiv n U _ xs)
        ((boundedCoefficientStructure d₁ (fun c => φ (X (.inr (.inl c))))).total f j) := by
  rw [NaturalStructure.toStructure_total_aeval, movingUniversalTarget_specialize_coefficients]

/-- Actual target quantities evaluate the disjoint target coefficient family,
including nullary primitives and zero-rank outputs. -/
theorem movingUniversalTarget_specialize_quantity_aeval
    [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
    (q : T₁.signature.Quantity)
    (xs : Assignment (fun s => Fin (n s) → U) (T₁.signature.quantityArity q).inputs)
    (j : Fin (n (T₁.signature.quantityArity q).output)) :
    (((movingUniversalTarget d₀ d₁ D).baseChange φ.toRingHom).toStructure U).quantity q xs j =
      aeval (assignmentCoordinatesEquiv n U _ xs)
        ((boundedCoefficientStructure d₁ (fun c => φ (X (.inr (.inl c))))).quantity q j) := by
  rw [NaturalStructure.toStructure_quantity_aeval, movingUniversalTarget_specialize_coefficients]

end ActualPrimitives

end SHIGURE.PolynomialRealizations
