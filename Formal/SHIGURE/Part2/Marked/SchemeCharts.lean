import Formal.SHIGURE.Part2.Marked.MarkedPointSurjectivity
import Formal.SHIGURE.Part2.Marked.MarkedUniversalGluing
import Formal.SHIGURE.Part2.Marked.MarkedChartFullFaithfulness
import Formal.SHIGURE.Part2.Marked.RelativeMarkPullback
import Formal.SHIGURE.Part2.Marked.ChartUniversalComparison
import Formal.SHIGURE.Part2.Marked.MarkedScheme
import Formal.SHIGURE.Part2.Marked.LineMarkedSchemes
import Formal.SHIGURE.Part2.Marked.SheafChartComparison
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Gluing marked charts and their universal realization

Construction 6.4 and Theorem 6.5 glue the explicit residual quotients
along determinant opens. The representing statement keeps every test
scheme and every marked realization with arbitrary carriers. Example 6.6
compares the rank-one quotient scheme with the actual projective spectrum.

## Implementation notes

The overlap opens are defined on the actual affine quotient schemes.
The ambient localized coordinate changes and their residual-ideal equality
are retained separately, so passing to quotient schemes does not discard
the coordinate calculation. The final scheme is mathlib's `GlueData.glued`.
-/

universe u

namespace SHIGURE.RealizationFamilies.Marked

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent
open scoped Matrix

noncomputable section

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

variable [Finite sig.SortType]

/-- The affine chart represents precisely the actual marked objects with
the indicated generating columns as a global basis, on every test scheme. -/
def chartGroupoidEquivPoints (I : ChartIndex (sig := sig) generators rank)
    (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k)) :
    Core ((hasBasisColumns P generators rank I (b := b)).FullSubcategory) ≌
      Discrete (Over.mk b ⟶ Over.mk (chartBase P generators rank I)) := by
  letI : (chartClassifierFunctor P generators rank I T b).IsEquivalence := {}
  exact (chartClassifierFunctor P generators rank I T b).asEquivalence

/-- Theorem 6.5 on every test scheme, with no affine or global-frame restriction. -/
def markedSchemePointEquiv (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k)) :
    (Over.mk b ⟶ Over.mk (markedSchemeBase P generators rank)) ≃ Mark P generators rank b :=
  Equiv.ofBijective
    (relativeMarkPullback P generators rank
      (markClass P generators rank (universalMarked P generators rank)))
    (universalMarkedPullback_bijective P generators rank T b)

/-- The representing bijection is the pullback of the actual universal realization. -/
theorem markedSchemePointEquiv_universal (T : Scheme.{u})
    (b : T ⟶ Spec (CommRingCat.of k))
    (f : Over.mk b ⟶ Over.mk (markedSchemeBase P generators rank)) :
    HEq (markedSchemePointEquiv P generators rank T b f)
      (markClass P generators rank ((schemeMarkedPullback P generators rank f.left
        (markedSchemeBase P generators rank)).obj (universalMarked P generators rank))) := by
  exact (relativeMarkPullback_heq P generators rank
    (markClass P generators rank (universalMarked P generators rank)) f).trans
      (heq_of_eq (markClass_pullback P generators rank f.left
        (markedSchemeBase P generators rank) (universalMarked P generators rank)))

/-- The representing bijection commutes with every test-scheme morphism. -/
theorem markedSchemePointEquiv_natural {T T' : Scheme.{u}} (a : T' ⟶ T)
    (b : T ⟶ Spec (CommRingCat.of k))
    (f : Over.mk b ⟶ Over.mk (markedSchemeBase P generators rank)) :
    markedSchemePointEquiv P generators rank T' (a ≫ b)
      ((Over.homMk a rfl : Over.mk (a ≫ b) ⟶ Over.mk b) ≫ f) =
      markPullback P generators rank a b (markedSchemePointEquiv P generators rank T b f) := by
  exact relativeMarkPullback_natural P generators rank
    (markClass P generators rank (universalMarked P generators rank)) a b f

/-- Object and arrow representability together, using the actual marked groupoid. -/
def markedGroupoidEquivPoints (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k)) :
    SchemeMarkedCore P generators rank b ≌
      Discrete (Over.mk b ⟶ Over.mk (markedSchemeBase P generators rank)) :=
  (markedCoreEquivDiscrete P generators rank b).trans
    (Discrete.equivalence (markedSchemePointEquiv P generators rank T b).symm)



end

end SHIGURE.RealizationFamilies.Marked
