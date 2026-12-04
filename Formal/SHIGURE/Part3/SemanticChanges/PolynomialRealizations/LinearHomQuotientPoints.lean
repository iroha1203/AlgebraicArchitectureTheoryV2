import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearResidualIdeal

/-! # Quotient points and the actual universal residual equations

This is the ring-theoretic descent step. It retains the ambient algebra map,
so later semantic recovery can compute every original matrix entry.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁) (A : NaturalModel R T₀ m) (B : NaturalModel R T₁ n)
  (fixed : Set T₀.signature.SortType)
  (ranks : ∀ s ∈ fixed, n (i.onSort s) = m s)
  (S : Type u) [CommRing S] [Algebra R S]

/-- An ambient point satisfying the actual ideal, without preselecting a model arrow. -/
abbrev LinearHomAmbientPoint :=
  {φ : UniversalMatrixRing R i.onSort m n fixed →ₐ[R] S //
    linearHomResidualIdeal i A B fixed ranks ≤ RingHom.ker φ.toRingHom}

/-- Every quotient point recovers its complete ambient evaluation map and conversely. -/
def linearHomQuotientPointEquiv :
    (LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) ≃
      LinearHomAmbientPoint i A B fixed ranks S where
  toFun f := ⟨f.comp (Ideal.Quotient.mkₐ R (linearHomResidualIdeal i A B fixed ranks)), by
    intro p hp
    change f (Ideal.Quotient.mk _ p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]⟩
  invFun φ := Ideal.Quotient.liftₐ (linearHomResidualIdeal i A B fixed ranks) φ.val
    (fun p hp => φ.property hp)
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    exact Ideal.Quotient.liftₐ_comp _ _ _
  right_inv φ := by
    apply Subtype.ext
    exact Ideal.Quotient.liftₐ_comp _ _ _

/-- Ambient evaluation of a quotient point is exactly composition with the quotient map. -/
theorem linearHomQuotientPointEquiv_val
    (f : LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) :
    (linearHomQuotientPointEquiv i A B fixed ranks S f).val =
      f.comp (Ideal.Quotient.mkₐ R (linearHomResidualIdeal i A B fixed ranks)) := rfl

/-- Test-algebra transport retains the same equations, without a flatness hypothesis. -/
def LinearHomAmbientPoint.map {S' : Type u} [CommRing S'] [Algebra R S']
    (φ : LinearHomAmbientPoint i A B fixed ranks S) (g : S →ₐ[R] S') :
    LinearHomAmbientPoint i A B fixed ranks S' :=
  ⟨g.comp φ.val, fun p hp => by
    change g (φ.val p) = 0
    have zero : φ.val p = 0 := φ.property hp
    rw [zero, map_zero]⟩

/-- Quotient descent is natural for every coefficient-algebra homomorphism. -/
theorem linearHomQuotientPointEquiv_natural {S' : Type u}
    [CommRing S'] [Algebra R S']
    (f : LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) (g : S →ₐ[R] S') :
    linearHomQuotientPointEquiv i A B fixed ranks S' (g.comp f) =
      (linearHomQuotientPointEquiv i A B fixed ranks S f).map i A B fixed ranks S g := by
  apply Subtype.ext
  rfl

end SHIGURE.PolynomialRealizations
