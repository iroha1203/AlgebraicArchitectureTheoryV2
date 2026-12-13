import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingPresentation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingAffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! # The relative affine chart for changes subject to Chapter 6 Laws

## Implementation notes

Proposition 7.9(1) uses the quotient of the moving chart so that the
closed immersion remembers all the original primitive and matrix variables.
The affine equivalence keeps the test algebra itself. Appendix B.2 also
gives the classification over global sections of every relative test scheme.
The two are compared by the canonical map into global sections, avoiding
a choice of identification of an affine algebra with those sections.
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
  {J₀ J₁ : Type u} (L₀ : J₀ → ArithmeticEquation R sig₀) (L₁ : J₁ → ArithmeticEquation R sig₁)
  [Finite J₀] [Finite J₁]

/-- Proposition 7.9(1) with the two finite Law families imposed at the moving endpoints. -/
def arithmeticMovingScheme : Over (Spec (CommRingCat.of R)) :=
  specOver (ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁)

/-- The chart's structure map is induced by the coefficient map of the full quotient. -/
theorem arithmeticMovingScheme_hom :
    (arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R (ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁))) := rfl

/-- The spectrum in Proposition 7.9(1) is affine over every commutative base. -/
instance arithmeticMovingScheme_isAffine :
    IsAffine (arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁).left := by
  change IsAffine (Spec (CommRingCat.of (ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁)))
  infer_instance

/-- Affineness of both spectra gives the relative affineness of the chart. -/
instance arithmeticMovingScheme_isAffineHom :
    IsAffineHom (arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁).hom :=
  @isAffineHom_of_isAffine (arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁).left
    (Spec (CommRingCat.of R)) (arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁).hom
    (arithmeticMovingScheme_isAffine E₀ E₁ d₀ d₁ D L₀ L₁) (isAffine_Spec _)

/-- The affine chart morphism of Proposition 7.9(1) is quasi-compact. -/
instance arithmeticMovingScheme_quasiCompact :
    QuasiCompact (arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁).hom := by
  infer_instance

/-- Affineness of the source gives quasi-separatedness of the chart morphism. -/
instance arithmeticMovingScheme_quasiSeparated :
    QuasiSeparated (arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁).hom :=
  @QuasiSeparated.of_quasiSeparatedSpace (arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁).left
    (Spec (CommRingCat.of R)) (arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁).hom
    (@quasiSeparatedSpace_of_isAffine (arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁).left
      (arithmeticMovingScheme_isAffine E₀ E₁ d₀ d₁ D L₀ L₁))

/-- The finite families in Proposition 7.9(1) give local finite presentation.
Together with quasi-compactness and quasi-separatedness this yields finite presentation. -/
instance arithmeticMovingScheme_locallyOfFinitePresentation
    [Finite sig₀.SortType] [Finite sig₀.Total] [Finite sig₀.Quantity]
    [Finite sig₁.Total] [Finite sig₁.Quantity] [Finite I₀] [Finite I₁] :
    LocallyOfFinitePresentation (arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁).hom := by
  rw [arithmeticMovingScheme_hom]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
  exact RingHom.finitePresentation_algebraMap.mpr
    (arithmeticMovingRing_finitePresentation E₀ E₁ d₀ d₁ D L₀ L₁)

/-- The quotient map inserts the Law locus into the original chart of Proposition 7.9. -/
def arithmeticMovingInclusion :
    arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁ ⟶ movingScheme E₀ E₁ d₀ d₁ D :=
  specOverMap (Ideal.Quotient.mkₐ R (movingArithmeticIdeal E₀ E₁ d₀ d₁ D L₀ L₁))

/-- The inclusion is a closed immersion by surjectivity of the actual quotient map. -/
instance arithmeticMovingInclusion_isClosedImmersion :
    IsClosedImmersion (arithmeticMovingInclusion E₀ E₁ d₀ d₁ D L₀ L₁).left :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.mk (movingArithmeticIdeal E₀ E₁ d₀ d₁ D L₀ L₁)))
    Ideal.Quotient.mk_surjective

/-- Proposition 7.9(1) recovers the full independent change over each affine test algebra. -/
def affineArithmeticMovingPointEquiv (S : Type u) [CommRing S] [Algebra R S] :
    (specOver S ⟶ arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁) ≃
      ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ S :=
  (affineAlgebraPointEquiv (R := R) (ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁) S).trans
    (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁)

/-- The affine classifier reads the original algebra map from its induced spectrum point. -/
theorem affineArithmeticMovingPointEquiv_specOverMap
    {S : Type u} [CommRing S] [Algebra R S]
    (q : ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁ →ₐ[R] S) :
    affineArithmeticMovingPointEquiv E₀ E₁ d₀ d₁ D L₀ L₁ S (specOverMap q) =
      arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁ q := by
  change arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁
    (affineAlgebraPointEquiv (R := R) (ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁) S
      (specOverMap q)) = _
  rw [affineAlgebraPointEquiv_specOverMap]

/-- Affine precomposition in Proposition 7.9(1) restricts both models and their linear change. -/
theorem affineArithmeticMovingPointEquiv_natural
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
    (p : specOver S ⟶ arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁) (g : S →ₐ[R] S') :
    affineArithmeticMovingPointEquiv E₀ E₁ d₀ d₁ D L₀ L₁ S' (specOverMap g ≫ p) =
      (affineArithmeticMovingPointEquiv E₀ E₁ d₀ d₁ D L₀ L₁ S p).mapTestAlgebra
        E₀ E₁ d₀ d₁ D L₀ L₁ g := by
  change arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁
    (affineAlgebraPointEquiv (R := R) (ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁) S'
      (specOverMap g ≫ p)) = _
  rw [affineAlgebraPointEquiv_precomp, arithmeticMovingEquiv_natural]
  rfl

/-- Appendix B.2 extends the classifier to every relative test scheme via global sections. -/
def arithmeticMovingSchemePointEquiv (T : Over (Spec (CommRingCat.of R))) :
    letI := globalSectionsAlgebra T
    (T ⟶ arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁) ≃
      ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ Γ(T.left, ⊤) := by
  letI := globalSectionsAlgebra T
  exact (specOverPointEquiv T (ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁)).trans
    (arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁)

/-- The scheme classifier uses the structural algebra on the test scheme's actual sections. -/
theorem arithmeticMovingSchemePointEquiv_apply
    (T : Over (Spec (CommRingCat.of R))) (p : T ⟶ arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁) :
    letI := globalSectionsAlgebra T
    arithmeticMovingSchemePointEquiv E₀ E₁ d₀ d₁ D L₀ L₁ T p =
      arithmeticMovingEquiv E₀ E₁ d₀ d₁ D L₀ L₁
        (specOverPointEquiv T (ArithmeticMovingRing E₀ E₁ d₀ d₁ D L₀ L₁) p) := rfl

/-- The closed immersion forgets just the Law proofs over all test schemes,
recovering the original change by the moving algebra classifier. -/
theorem arithmeticMovingSchemePointEquiv_val
    (T : Over (Spec (CommRingCat.of R))) (p : T ⟶ arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁) :
    letI := globalSectionsAlgebra T
    (arithmeticMovingSchemePointEquiv E₀ E₁ d₀ d₁ D L₀ L₁ T p).val =
      movingPointEquiv E₀ E₁ d₀ d₁ D (specOverPointEquiv T (MovingCoordinateRing E₀ E₁ d₀ d₁ D)
        (p ≫ arithmeticMovingInclusion E₀ E₁ d₀ d₁ D L₀ L₁)) := by
  letI := globalSectionsAlgebra T
  rw [arithmeticMovingSchemePointEquiv_apply, arithmeticMovingEquiv_val,
    arithmeticMovingInclusion, specOverPointEquiv_postcomp]

/-- General relative precomposition acts by pullback of global sections in Appendix B.2. -/
theorem arithmeticMovingSchemePointEquiv_natural
    {T T' : Over (Spec (CommRingCat.of R))}
    (f : T' ⟶ T) (p : T ⟶ arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁) :
    letI := globalSectionsAlgebra T
    letI := globalSectionsAlgebra T'
    arithmeticMovingSchemePointEquiv E₀ E₁ d₀ d₁ D L₀ L₁ T' (f ≫ p) =
      (arithmeticMovingSchemePointEquiv E₀ E₁ d₀ d₁ D L₀ L₁ T p).mapTestAlgebra
        E₀ E₁ d₀ d₁ D L₀ L₁ (globalSectionsMap f) := by
  letI := globalSectionsAlgebra T
  letI := globalSectionsAlgebra T'
  rw [arithmeticMovingSchemePointEquiv_apply, specOverPointEquiv_precomp,
    arithmeticMovingEquiv_natural]
  rfl

/-- On affine tests the two classifiers agree along the canonical map into global sections. -/
theorem arithmeticMovingSchemePointEquiv_affine
    (S : Type u) [CommRing S] [Algebra R S]
    (p : specOver S ⟶ arithmeticMovingScheme E₀ E₁ d₀ d₁ D L₀ L₁) :
    letI := globalSectionsAlgebra (specOver (k := R) S)
    arithmeticMovingSchemePointEquiv E₀ E₁ d₀ d₁ D L₀ L₁ (specOver S) p =
      (affineArithmeticMovingPointEquiv E₀ E₁ d₀ d₁ D L₀ L₁ S p).mapTestAlgebra
        E₀ E₁ d₀ d₁ D L₀ L₁ (specOverPointEquiv (specOver (k := R) S) S (𝟙 _)) := by
  letI := globalSectionsAlgebra (specOver (k := R) S)
  rw [arithmeticMovingSchemePointEquiv_apply, affineAlgebraPointEquiv_globalSections,
    arithmeticMovingEquiv_natural]
  rfl

end SHIGURE.PolynomialRealizations
