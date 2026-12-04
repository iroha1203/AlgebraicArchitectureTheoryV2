import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPrimitiveAmbient

/-! # Algebra points of the moving primitive ambient

The free polynomial algebra parametrizes both independent bounded coefficient
arrays and every matrix with the prescribed fixed components, naturally in all
commutative test algebras.

## Implementation notes

The nested sum of variables is split into its three independent assignments,
then the existing matrix assignment equivalence reconstructs the fixed matrix.
Using `aeval` retains arbitrary primitive sets and arbitrary coefficient rings;
no chosen finite enumeration of primitive symbols is introduced.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  {i : Interpretation T₀ T₁} {m : T₀.signature.SortType → ℕ}
  {n : T₁.signature.SortType → ℕ} {K : Signature.{u}} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds T₀.signature) (d₁ : PrimitiveDegreeBounds T₁.signature)
  (D : MovingFixedData R i m n K ρ)

namespace MovingRawPoint

variable {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']

/-- Transport the two arrays and the actual fixed matrix entrywise. -/
def map (g : S →+* S') (p : MovingRawPoint d₀ d₁ D S) :
    MovingRawPoint d₀ d₁ D S' :=
  ⟨fun c => g (p.1 c), fun c => g (p.2.1 c),
    ⟨p.2.2.val.map g, fixedMatrices_map D.fixedSorts D.fixedRanks _ g p.2.2.property⟩⟩

/-- Identity coefficient transport fixes the complete raw point. -/
@[simp] theorem map_id (p : MovingRawPoint d₀ d₁ D S) :
    map d₀ d₁ D (RingHom.id S) p = p := by
  rcases p with ⟨a, b, M, hM⟩
  rfl

/-- Successive raw point transports agree with composition. -/
theorem map_comp (g : S →+* S') (h : S' →+* S'')
    (p : MovingRawPoint d₀ d₁ D S) :
    map d₀ d₁ D h (map d₀ d₁ D g p) = map d₀ d₁ D (h.comp g) p := rfl

end MovingRawPoint

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Split a moving variable assignment into both bounded arrays and its fixed matrix. -/
def movingVariableAssignmentEquiv :
    (MovingPrimitiveVariable i m n d₀ d₁ D.fixedSorts → S) ≃
      MovingRawPoint d₀ d₁ D S where
  toFun x := ⟨fun c => x (.inl c), fun c => x (.inr (.inl c)),
    matrixAssignmentEquiv (R := R) D.fixedSorts D.fixedRanks S
      (fun h => x (.inr (.inr h)))⟩
  invFun p := Sum.elim p.1 (Sum.elim p.2.1
    ((matrixAssignmentEquiv (R := R) D.fixedSorts D.fixedRanks S).symm p.2.2))
  left_inv x := by
    funext v
    rcases v with c | (c | h)
    · rfl
    · rfl
    · exact congrFun ((matrixAssignmentEquiv (R := R) D.fixedSorts
        D.fixedRanks S).symm_apply_apply (fun h => x (.inr (.inr h)))) h
  right_inv p := by
    rcases p with ⟨a, b, M⟩
    change (a, b, (matrixAssignmentEquiv (R := R) D.fixedSorts D.fixedRanks S)
      ((matrixAssignmentEquiv (R := R) D.fixedSorts D.fixedRanks S).symm M)) = _
    rw [Equiv.apply_symm_apply]

/-- All algebra points of the common free ring, including both independent endpoints. -/
def movingAmbientPointEquiv :
    (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S) ≃
      MovingRawPoint d₀ d₁ D S :=
  (show (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S) ≃
      (MovingPrimitiveVariable i m n d₀ d₁ D.fixedSorts → S) from
    { toFun := fun φ v => φ (X v)
      invFun := aeval
      left_inv := fun φ => (aeval_unique φ).symm
      right_inv := fun x => funext (aeval_X x) }).trans
    (movingVariableAssignmentEquiv d₀ d₁ D S)

/-- The forward equivalence reads each original source indeterminate. -/
@[simp] theorem movingAmbientPointEquiv_source
    (φ : MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S)
    (c : BoundedPrimitiveCoefficientIndex m d₀) :
    (movingAmbientPointEquiv d₀ d₁ D S φ).1 c = φ (X (.inl c)) := rfl

/-- The target array uses its own disjoint original indeterminates. -/
@[simp] theorem movingAmbientPointEquiv_target
    (φ : MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S)
    (c : BoundedPrimitiveCoefficientIndex n d₁) :
    (movingAmbientPointEquiv d₀ d₁ D S φ).2.1 c = φ (X (.inr (.inl c))) := rfl

/-- Inverse algebra points recover every source coefficient. -/
@[simp] theorem movingAmbientPointEquiv_symm_X_source
    (p : MovingRawPoint d₀ d₁ D S) (c : BoundedPrimitiveCoefficientIndex m d₀) :
    (movingAmbientPointEquiv d₀ d₁ D S).symm p (X (.inl c)) = p.1 c :=
  aeval_X _ _

/-- Inverse algebra points recover every target coefficient. -/
@[simp] theorem movingAmbientPointEquiv_symm_X_target
    (p : MovingRawPoint d₀ d₁ D S) (c : BoundedPrimitiveCoefficientIndex n d₁) :
    (movingAmbientPointEquiv d₀ d₁ D S).symm p (X (.inr (.inl c))) = p.2.1 c :=
  aeval_X _ _

/-- Inverse algebra points recover each variable matrix entry at its original indices. -/
@[simp] theorem movingAmbientPointEquiv_symm_X_matrix
    (p : MovingRawPoint d₀ d₁ D S)
    (h : UniversalMatrixVariable i.onSort m n D.fixedSorts) :
    (movingAmbientPointEquiv d₀ d₁ D S).symm p (X (.inr (.inr h))) =
      p.2.2.val h.1.val h.2.1 h.2.2 :=
  aeval_X _ _

/-- The forward matrix is precisely the coefficient image of the original universal H. -/
theorem movingAmbientPointEquiv_matrix
    (φ : MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S) :
    (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val =
      (movingUniversalMatrix d₀ d₁ D).map φ.toRingHom := by
  classical
  funext s a b
  change universalMatrixEvaluation (R := R) D.fixedSorts D.fixedRanks S
    (fun h => φ (X (.inr (.inr h)))) s a b = _
  by_cases hs : s ∈ D.fixedSorts
  · rw [universalMatrixEvaluation_mem (R := R) D.fixedSorts D.fixedRanks S _ s hs]
    change _ = φ ((rename (fun h => Sum.inr (Sum.inr h)))
      (universalStateMatrix (R := R) D.fixedSorts D.fixedRanks s a b))
    rw [universalStateMatrix_mem D.fixedSorts D.fixedRanks s hs]
    split_ifs <;> simp only [map_one, map_zero]
  · rw [universalMatrixEvaluation_not_mem (R := R) D.fixedSorts D.fixedRanks S _ s hs]
    change _ = φ ((rename (fun h => Sum.inr (Sum.inr h)))
      (universalStateMatrix (R := R) D.fixedSorts D.fixedRanks s a b))
    rw [universalStateMatrix_not_mem D.fixedSorts D.fixedRanks s hs, rename_X]

/-- Evaluating H at the inverse point recovers the entire supplied fixed matrix. -/
theorem movingAmbientPointEquiv_symm_matrix (p : MovingRawPoint d₀ d₁ D S) :
    (movingUniversalMatrix d₀ d₁ D).map
      ((movingAmbientPointEquiv d₀ d₁ D S).symm p).toRingHom = p.2.2.val := by
  rw [← movingAmbientPointEquiv_matrix,
    Equiv.apply_symm_apply]

variable {S} {S' : Type u} [CommRing S'] [Algebra R S']

/-- All three independent components commute with arbitrary test-algebra maps. -/
theorem movingAmbientPointEquiv_naturality (g : S →ₐ[R] S')
    (φ : MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S) :
    movingAmbientPointEquiv d₀ d₁ D S' (g.comp φ) =
      MovingRawPoint.map d₀ d₁ D g.toRingHom (movingAmbientPointEquiv d₀ d₁ D S φ) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Subtype.ext
      change universalMatrixEvaluation (R := R) D.fixedSorts D.fixedRanks S'
        (fun h => g (φ (X (.inr (.inr h))))) =
          (universalMatrixEvaluation (R := R) D.fixedSorts D.fixedRanks S
            (fun h => φ (X (.inr (.inr h))))).map g.toRingHom
      exact universalMatrixEvaluation_naturality D.fixedSorts D.fixedRanks g _

/-- The inverse reconstruction also commutes with arbitrary test-algebra maps. -/
theorem movingAmbientPointEquiv_symm_naturality (g : S →ₐ[R] S')
    (p : MovingRawPoint d₀ d₁ D S) :
    (movingAmbientPointEquiv d₀ d₁ D S').symm (MovingRawPoint.map d₀ d₁ D g.toRingHom p) =
      g.comp ((movingAmbientPointEquiv d₀ d₁ D S).symm p) := by
  apply (movingAmbientPointEquiv d₀ d₁ D S').injective
  rw [Equiv.apply_symm_apply, movingAmbientPointEquiv_naturality,
    Equiv.apply_symm_apply]

end SHIGURE.PolynomialRealizations
