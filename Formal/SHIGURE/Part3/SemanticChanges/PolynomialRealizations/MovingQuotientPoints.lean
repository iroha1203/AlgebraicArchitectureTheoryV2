import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingResidualIdeal

/-! # Quotient points retain their complete ambient algebra map

The generic quotient universal property is bundled once and specialized to
the moving change ideal. No surjectivity assumption on the test point is used.
-/
universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

section Quotient
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (J : Ideal A) (S : Type u) [CommRing S] [Algebra R S]

/-- The quotient universal property for arbitrary algebra points, retaining the ambient map. -/
def quotientAlgebraPointEquiv :
    (A ⧸ J →ₐ[R] S) ≃ {φ : A →ₐ[R] S // J ≤ RingHom.ker φ.toRingHom} where
  toFun f := ⟨f.comp (Ideal.Quotient.mkₐ R J), by
    intro a ha
    change f (Ideal.Quotient.mk J a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]⟩
  invFun φ := Ideal.Quotient.liftₐ J φ.val (fun a ha => φ.property ha)
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    exact Ideal.Quotient.liftₐ_comp _ _ _
  right_inv φ := by
    apply Subtype.ext
    exact Ideal.Quotient.liftₐ_comp _ _ _

/-- The entire recovered ambient map is composition with the actual quotient map. -/
@[simp] theorem quotientAlgebraPointEquiv_val (q : A ⧸ J →ₐ[R] S) :
    (quotientAlgebraPointEquiv J S q).val = q.comp (Ideal.Quotient.mkₐ R J) := rfl

/-- Descending an ambient solution and then reading an original polynomial returns its value. -/
@[simp] theorem quotientAlgebraPointEquiv_symm_mk
    (φ : {φ : A →ₐ[R] S // J ≤ RingHom.ker φ.toRingHom}) (a : A) :
    (quotientAlgebraPointEquiv J S).symm φ (Ideal.Quotient.mkₐ R J a) = φ.val a := rfl

end Quotient

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  (S : Type u) [CommRing S] [Algebra R S]

/-- An ambient solution imposes the whole combined ideal without preselecting semantic models. -/
abbrev MovingAmbientSolution :=
  {φ : MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S //
    movingChangeIdeal E₀ E₁ d₀ d₁ D ≤ RingHom.ker φ.toRingHom}

/-- All moving quotient points correspond to all ambient maps annihilating the actual ideal. -/
def movingQuotientPointEquiv :
    (MovingCoordinateRing E₀ E₁ d₀ d₁ D →ₐ[R] S) ≃
      MovingAmbientSolution E₀ E₁ d₀ d₁ D S :=
  quotientAlgebraPointEquiv (movingChangeIdeal E₀ E₁ d₀ d₁ D) S

/-- Composition with every test-algebra map preserves the entire ideal condition. -/
def MovingAmbientSolution.map {S' : Type u} [CommRing S'] [Algebra R S']
    (φ : MovingAmbientSolution E₀ E₁ d₀ d₁ D S) (g : S →ₐ[R] S') :
    MovingAmbientSolution E₀ E₁ d₀ d₁ D S' :=
  ⟨g.comp φ.val, fun a ha => by
    change g (φ.val a) = 0
    rw [show φ.val a = 0 from φ.property ha, map_zero]⟩

/-- Quotient descent is natural without injectivity, flatness or nontriviality hypotheses. -/
theorem movingQuotientPointEquiv_natural {S' : Type u}
    [CommRing S'] [Algebra R S']
    (q : MovingCoordinateRing E₀ E₁ d₀ d₁ D →ₐ[R] S) (g : S →ₐ[R] S') :
    movingQuotientPointEquiv E₀ E₁ d₀ d₁ D S' (g.comp q) =
      (movingQuotientPointEquiv E₀ E₁ d₀ d₁ D S q).map E₀ E₁ d₀ d₁ D S g := by
  apply Subtype.ext
  rfl

end SHIGURE.PolynomialRealizations
