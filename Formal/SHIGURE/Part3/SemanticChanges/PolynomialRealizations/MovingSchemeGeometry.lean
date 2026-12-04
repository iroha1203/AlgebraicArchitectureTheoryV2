import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingAffineScheme
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingFinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # Affineness and compactness of the actual moving chart

These geometric properties follow from the actual relative spectrum and do
not require finite primitive or Law families. Finite presentation is proved
separately from explicit finite coefficient supports.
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

/-- The moving chart is an actual affine scheme over every commutative base ring. -/
instance movingScheme_isAffine : IsAffine (movingScheme E₀ E₁ d₀ d₁ D).left := by
  change IsAffine (Spec (CommRingCat.of (MovingCoordinateRing E₀ E₁ d₀ d₁ D)))
  infer_instance

/-- Its structure morphism is affine without any finiteness restriction on the primitive families. -/
instance movingScheme_isAffineHom : IsAffineHom (movingScheme E₀ E₁ d₀ d₁ D).hom :=
  @isAffineHom_of_isAffine (movingScheme E₀ E₁ d₀ d₁ D).left
    (Spec (CommRingCat.of R)) (movingScheme E₀ E₁ d₀ d₁ D).hom
    (movingScheme_isAffine E₀ E₁ d₀ d₁ D) (isAffine_Spec _)

/-- Affineness makes the original structure morphism quasi-compact. -/
instance movingScheme_quasiCompact : QuasiCompact (movingScheme E₀ E₁ d₀ d₁ D).hom := by
  infer_instance

/-- The original structure morphism is quasi-separated because its source is affine. -/
instance movingScheme_quasiSeparated : QuasiSeparated (movingScheme E₀ E₁ d₀ d₁ D).hom :=
  @QuasiSeparated.of_quasiSeparatedSpace (movingScheme E₀ E₁ d₀ d₁ D).left
    (Spec (CommRingCat.of R)) (movingScheme E₀ E₁ d₀ d₁ D).hom
    (@quasiSeparatedSpace_of_isAffine (movingScheme E₀ E₁ d₀ d₁ D).left
      (movingScheme_isAffine E₀ E₁ d₀ d₁ D))

/-- Finite primitive and Law families make the actual chart morphism locally of finite presentation.
Together with its proved quasi-compactness and quasi-separatedness, this is the finite-presentation
condition for the relative affine chart. No Noetherian hypothesis is required. -/
instance movingScheme_locallyOfFinitePresentation
    [Finite sig₀.SortType] [Finite sig₀.Total] [Finite sig₀.Quantity]
    [Finite sig₁.Total] [Finite sig₁.Quantity] [Finite I₀] [Finite I₁] :
    LocallyOfFinitePresentation (movingScheme E₀ E₁ d₀ d₁ D).hom := by
  rw [movingScheme_hom]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
  exact RingHom.finitePresentation_algebraMap.mpr
    (movingCoordinateRing_finitePresentation E₀ E₁ d₀ d₁ D)

end SHIGURE.PolynomialRealizations
