import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticAssembly

/-! # All quotient points classify independently supplied semantic changes

The two inverse identities recover whole models and the whole change matrix.
The inverse is extracted from semantic inputs before proving its ideal
condition; the inputs contain no universal-coordinate certificate.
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

/-- Extracting coordinates from the assembled models recovers the original entire raw point. -/
theorem movingSemanticOfAmbient_rawPoint
    (φ : MovingAmbientSolution E₀ E₁ d₀ d₁ D S) :
    (movingSemanticOfAmbient E₀ E₁ d₀ d₁ D φ).rawPoint E₀ E₁ d₀ d₁ D =
      movingAmbientPointEquiv d₀ d₁ D S φ.val := by
  apply Prod.ext
  · exact (boundedPrimitivePolynomialEquiv d₀).symm_apply_apply _
  · apply Prod.ext
    · exact (boundedPrimitivePolynomialEquiv d₁).symm_apply_apply _
    · apply Subtype.ext
      exact movingFixedNaturalChange_matrices E₀ E₁ d₀ d₁ D φ.val φ.property

/-- Forward assembly after semantic extraction recovers both independent models and H. -/
theorem movingSemanticOfAmbient_ambientSolution
    (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) :
    movingSemanticOfAmbient E₀ E₁ d₀ d₁ D (p.ambientSolution E₀ E₁ d₀ d₁ D) = p := by
  apply MovingSemanticPoint.ext
  · change (movingAmbientPointEquiv d₀ d₁ D S (p.ambientMap E₀ E₁ d₀ d₁ D)).sourceStructure
      d₀ d₁ D = p.source.val
    rw [MovingTestSemanticPoint.ambientMap_recovers, MovingTestSemanticPoint.rawPoint_source]
  · change (movingAmbientPointEquiv d₀ d₁ D S (p.ambientMap E₀ E₁ d₀ d₁ D)).targetStructure
      d₀ d₁ D = p.target.val
    rw [MovingTestSemanticPoint.ambientMap_recovers, MovingTestSemanticPoint.rawPoint_target]
  · change (movingFixedNaturalChange E₀ E₁ d₀ d₁ D
      (p.ambientMap E₀ E₁ d₀ d₁ D) (p.ambientMap_kills_ideal E₀ E₁ d₀ d₁ D)).val.val.matrices = _
    rw [movingFixedNaturalChange_matrices, MovingTestSemanticPoint.ambientMap_recovers]
    rfl

/-- The full combined ideal is equivalent to independently chosen bounded semantic changes. -/
def movingAmbientSemanticEquiv :
    MovingAmbientSolution E₀ E₁ d₀ d₁ D S ≃
      MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D where
  toFun := movingSemanticOfAmbient E₀ E₁ d₀ d₁ D
  invFun := MovingTestSemanticPoint.ambientSolution E₀ E₁ d₀ d₁ D
  left_inv φ := by
    apply Subtype.ext
    apply (movingAmbientPointEquiv d₀ d₁ D S).injective
    change movingAmbientPointEquiv d₀ d₁ D S
      ((movingSemanticOfAmbient E₀ E₁ d₀ d₁ D φ).ambientMap E₀ E₁ d₀ d₁ D) = _
    rw [MovingTestSemanticPoint.ambientMap_recovers, movingSemanticOfAmbient_rawPoint]
  right_inv := movingSemanticOfAmbient_ambientSolution E₀ E₁ d₀ d₁ D

/-- Proposition 7.9's quotient classifies all independent bounded endpoint models and fixed changes. -/
def movingPointEquiv :
    (MovingCoordinateRing E₀ E₁ d₀ d₁ D →ₐ[R] S) ≃
      MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D :=
  (movingQuotientPointEquiv E₀ E₁ d₀ d₁ D S).trans
    (movingAmbientSemanticEquiv E₀ E₁ d₀ d₁ D)

end SHIGURE.PolynomialRealizations
