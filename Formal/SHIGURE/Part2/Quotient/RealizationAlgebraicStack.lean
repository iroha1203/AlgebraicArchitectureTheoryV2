import Formal.SHIGURE.Part2.Quotient.RealizationQuotientEquivalence
import Formal.SHIGURE.Part2.Quotient.RealizationDiagonal
import Formal.SHIGURE.Part2.Quotient.RealizationAtlasRepresentation

/-! # Algebraicity of the fixed-rank realization stack

Every test fiber of the original based atlas is its actual frame scheme.
Native frame torsors give its smoothness and surjectivity. Actual fppf
realization descent and the scheme-represented diagonal complete the
algebraic-stack structure without a smoothness assumption on the Law scheme.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory Pseudofunctor.StrongTrans CategoryTheory.MonObj

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- Over the object E, the actual 2-fiber of the based atlas is the
representing frame scheme, with its original projection to T. -/
def basedAtlasFrameRepresentation {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    SchemeRepresentationOver
      (twoFiberProduct (basedAtlas P rank)
        (schemePoint _ (realizationFiberObject P rank E)))
      (twoFiberProjection₂ (basedAtlas P rank)
        (schemePoint _ (realizationFiberObject P rank E))) where
  total := (frameScheme P rank E).left
  projection := (frameScheme P rank E).hom
  equivalence := (basedAtlasFrameRepresentationAux P rank E).equivalence
  over := (basedAtlasFrameRepresentationAux P rank E).over

/-- The test fiber of the based atlas is the frame torsor, hence smooth
without any smoothness hypothesis on the Law-defined scheme X_n itself. -/
theorem basedAtlas_smooth : RepresentablySmooth (basedAtlas P rank) := by
  intro T x
  let E : SchemeRealization P rank x.of.obj.1.as := ⟨x.of.obj.2, x.of.property⟩
  refine ⟨basedAtlasFrameRepresentation P rank E, ?_⟩
  haveI := frameGroup_smooth (k := k) (sig := sig) rank
  exact (frameTorsor P rank E).smooth_projection

/-- Local free frames give surjectivity of every test fiber of the based atlas. -/
theorem basedAtlas_surjective : RepresentablySurjective (basedAtlas P rank) := by
  intro T x
  let E : SchemeRealization P rank x.of.obj.1.as := ⟨x.of.obj.2, x.of.property⟩
  refine ⟨basedAtlasFrameRepresentation P rank E, ?_⟩
  exact (frameTorsor P rank E).surjective_projection

/-- Theorem 6.7 proves algebraicity in the general algebraic-space-diagonal
sense from the actual stronger scheme-diagonal and scheme-atlas results. -/
theorem realization_isAlgebraicStack :
    IsAlgebraicStack (schemeRealizationCorePseudofunctor P rank) := by
  letI := schemeRealizationCore_isFppfStack P rank
  exact isAlgebraicStack_of_schemeAtlas (schemeRealizationCorePseudofunctor P rank)
    (realization_diagonal_representable P rank) (basedScheme P rank)
    (basedAtlas P rank) (basedAtlas_smooth P rank) (basedAtlas_surjective P rank)

end

end SHIGURE.RealizationFamilies.Quotient
