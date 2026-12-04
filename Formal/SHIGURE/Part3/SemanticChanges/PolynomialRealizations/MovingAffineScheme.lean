import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.AffineAlgebraPoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointNaturality

/-! # The relative affine scheme of independent moving changes

The actual spectrum of the full coordinate ring represents all independent
bounded endpoint models and their fixed natural linear changes. Its affine
point equivalence uses the generic relative Spec correspondence, and its
naturality compares with independently defined semantic restriction.
-/
universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations
open CategoryTheory AlgebraicGeometry
variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)

/-- Proposition 7.9's relative affine chart is the spectrum of the actual full residual quotient. -/
def movingScheme : Over (Spec (CommRingCat.of R)) :=
  specOver (MovingCoordinateRing E₀ E₁ d₀ d₁ D)

/-- The chart's structure morphism is the actual spectrum of its base algebra map. -/
@[simp] theorem movingScheme_hom :
    (movingScheme E₀ E₁ d₀ d₁ D).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R (MovingCoordinateRing E₀ E₁ d₀ d₁ D))) := rfl

/-- All affine test-scheme points recover their entire original coordinate-algebra map. -/
def movingAffineAlgebraPointEquiv (S : Type u) [CommRing S] [Algebra R S] :
    (specOver S ⟶ movingScheme E₀ E₁ d₀ d₁ D) ≃
      (MovingCoordinateRing E₀ E₁ d₀ d₁ D →ₐ[R] S) :=
  affineAlgebraPointEquiv (R := R) (MovingCoordinateRing E₀ E₁ d₀ d₁ D) S

/-- Every affine scheme point corresponds to independent actual models, bounds and fixed change. -/
def affineMovingPointEquiv (S : Type u) [CommRing S] [Algebra R S] :
    (specOver S ⟶ movingScheme E₀ E₁ d₀ d₁ D) ≃
      MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D :=
  (movingAffineAlgebraPointEquiv E₀ E₁ d₀ d₁ D S).trans
    (movingPointEquiv E₀ E₁ d₀ d₁ D)

/-- The spectrum point induced by q recovers exactly q's independent semantic data. -/
theorem affineMovingPointEquiv_specOverMap
    (S : Type u) [CommRing S] [Algebra R S]
    (q : MovingCoordinateRing E₀ E₁ d₀ d₁ D →ₐ[R] S) :
    affineMovingPointEquiv E₀ E₁ d₀ d₁ D S (specOverMap q) =
      movingPointEquiv E₀ E₁ d₀ d₁ D q := by
  change movingPointEquiv E₀ E₁ d₀ d₁ D
    (affineAlgebraPointEquiv (R := R) (MovingCoordinateRing E₀ E₁ d₀ d₁ D) S
      (specOverMap q)) = _
  rw [affineAlgebraPointEquiv_specOverMap]

/-- Affine scheme precomposition agrees with independent semantic coefficient transport. -/
theorem affineMovingPointEquiv_natural
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
    (p : specOver S ⟶ movingScheme E₀ E₁ d₀ d₁ D) (g : S →ₐ[R] S') :
    affineMovingPointEquiv E₀ E₁ d₀ d₁ D S' (specOverMap g ≫ p) =
      (affineMovingPointEquiv E₀ E₁ d₀ d₁ D S p).mapTestAlgebra E₀ E₁ d₀ d₁ D g := by
  change movingPointEquiv E₀ E₁ d₀ d₁ D
    (affineAlgebraPointEquiv (R := R) (MovingCoordinateRing E₀ E₁ d₀ d₁ D) S'
      (specOverMap g ≫ p)) = _
  rw [affineAlgebraPointEquiv_precomp, movingPointEquiv_natural]
  rfl

end SHIGURE.PolynomialRealizations
