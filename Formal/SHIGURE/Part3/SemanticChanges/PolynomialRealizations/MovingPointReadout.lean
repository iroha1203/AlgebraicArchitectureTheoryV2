import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticEquivalence

/-! # Full primitive and matrix readout of the moving point classification

Whole natural structures and the entire natural linear family are retained.
The inverse reads every original coefficient and variable matrix entry from
its quotient class. Actual model arrows are read on every test algebra.
-/
universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations
open MvPolynomial
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  (q : MovingCoordinateRing E₀ E₁ d₀ d₁ D →ₐ[R] S)

/-- The full source primitive family retains the point's entire independent raw source. -/
@[simp] theorem movingPointEquiv_source_val :
    (movingPointEquiv E₀ E₁ d₀ d₁ D q).source.val =
      (movingAmbientPointEquiv d₀ d₁ D S
        (q.comp (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D)))).sourceStructure d₀ d₁ D := rfl

/-- The target family independently retains its complete raw structure. -/
@[simp] theorem movingPointEquiv_target_val :
    (movingPointEquiv E₀ E₁ d₀ d₁ D q).target.val =
      (movingAmbientPointEquiv d₀ d₁ D S
        (q.comp (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D)))).targetStructure d₀ d₁ D := rfl

/-- The recovered matrix is the point's complete original H, including its fixed components. -/
theorem movingPointEquiv_change_matrices :
    (movingPointEquiv E₀ E₁ d₀ d₁ D q).change.val.val.matrices =
      (movingAmbientPointEquiv d₀ d₁ D S
        (q.comp (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D)))).2.2.val := by
  exact movingFixedNaturalChange_matrices E₀ E₁ d₀ d₁ D
    (movingQuotientPointEquiv E₀ E₁ d₀ d₁ D S q).val
    (movingQuotientPointEquiv E₀ E₁ d₀ d₁ D S q).property

/-- All test-algebra values of the actual change retain the original complete matrix family. -/
@[simp] theorem movingPointEquiv_change_family :
    (movingPointEquiv E₀ E₁ d₀ d₁ D q).change.val.val =
      (movingAmbientPointEquiv d₀ d₁ D S
        (q.comp (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D)))).2.2.val.toNatural := rfl

/-- The recovered original Part I model arrow has the original H on every test algebra. -/
theorem movingPointEquiv_toModelHom_apply
    (U : Type u) [CommRing U] [Algebra S U] (s : sig₀.SortType) (x : Fin (m s) → U) :
    ((movingPointEquiv E₀ E₁ d₀ d₁ D q).change.val.toModelHom U).hom.onSort s x =
      (movingAmbientPointEquiv d₀ d₁ D S
        (q.comp (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D)))).2.2.val.toNatural.app U s x := rfl

variable (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D)

/-- Descending the independent source reads every original bounded coefficient. -/
theorem movingPointEquiv_symm_X_source (c : BoundedPrimitiveCoefficientIndex m d₀) :
    (movingPointEquiv E₀ E₁ d₀ d₁ D).symm p
      (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D) (X (.inl c))) =
      (boundedPrimitivePolynomialEquiv d₀).symm ⟨p.source.val, p.sourceBound⟩ c := by
  change p.ambientMap E₀ E₁ d₀ d₁ D (X (.inl c)) = _
  exact movingAmbientPointEquiv_symm_X_source
    (R := R) (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
    (m := m) (n := n) (K := K) (ρ := ρ) d₀ d₁ D S (p.rawPoint E₀ E₁ d₀ d₁ D) c

/-- Target quotient variables retain the independently specified target coefficients. -/
theorem movingPointEquiv_symm_X_target (c : BoundedPrimitiveCoefficientIndex n d₁) :
    (movingPointEquiv E₀ E₁ d₀ d₁ D).symm p
      (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D) (X (.inr (.inl c)))) =
      (boundedPrimitivePolynomialEquiv d₁).symm ⟨p.target.val, p.targetBound⟩ c := by
  change p.ambientMap E₀ E₁ d₀ d₁ D (X (.inr (.inl c))) = _
  exact movingAmbientPointEquiv_symm_X_target
    (R := R) (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
    (m := m) (n := n) (K := K) (ρ := ρ) d₀ d₁ D S (p.rawPoint E₀ E₁ d₀ d₁ D) c

/-- Every free matrix entry is recovered at its original quotient variable. -/
theorem movingPointEquiv_symm_X_matrix
    (v : UniversalMatrixVariable i.onSort m n D.fixedSorts) :
    (movingPointEquiv E₀ E₁ d₀ d₁ D).symm p
      (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D) (X (.inr (.inr v)))) =
      p.change.val.val.matrices v.1.val v.2.1 v.2.2 := by
  change p.ambientMap E₀ E₁ d₀ d₁ D (X (.inr (.inr v))) = _
  exact movingAmbientPointEquiv_symm_X_matrix
    (R := R) (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
    (m := m) (n := n) (K := K) (ρ := ρ) d₀ d₁ D S (p.rawPoint E₀ E₁ d₀ d₁ D) v

end SHIGURE.PolynomialRealizations
