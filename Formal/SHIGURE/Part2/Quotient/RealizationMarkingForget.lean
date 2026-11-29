import Formal.SHIGURE.Part2.Quotient.RealizationQuotientEquivalence
import Formal.SHIGURE.Part2.Quotient.MarkingForgetRepresentation

/-! # Geometry of the marking-forgetful realization map

The native two-fibers are the actual scheme of surjective markings.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory Pseudofunctor.StrongTrans CategoryTheory.MonObj

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The marking-forgetful map has scheme-represented test fibers. -/
theorem markingForget_representable (generators : sig.SortType → ℕ) :
    RepresentableBySchemes (markingForget P rank generators) := by
  intro T x
  let E : SchemeRealization P rank x.of.obj.1.as := ⟨x.of.obj.2, x.of.property⟩
  exact ⟨markingForgetRepresentationAux P rank generators E⟩

/-- The space of surjective markings is an open in a relative vector
bundle, giving smoothness without a condition on the Law scheme. -/
theorem markingForget_smooth (generators : sig.SortType → ℕ) :
    RepresentablySmooth (markingForget P rank generators) := by
  intro T x
  let E : SchemeRealization P rank x.of.obj.1.as := ⟨x.of.obj.2, x.of.property⟩
  refine ⟨markingForgetRepresentationAux P rank generators E, ?_⟩
  rw [markingForgetRepresentationAux_projection]
  exact markingScheme_smooth E.obj.carrier (fun s => (E.property.1 s).1) generators

/-- For m_s ≥ n_s every local frame admits the standard m_s-generator
projection. This is the explicit assumption for surjectivity in 6.4. -/
theorem markingForget_surjective (generators : sig.SortType → ℕ)
    (enough : ∀ s, rank s ≤ generators s) :
    RepresentablySurjective (markingForget P rank generators) := by
  intro T x
  let E : SchemeRealization P rank x.of.obj.1.as := ⟨x.of.obj.2, x.of.property⟩
  refine ⟨markingForgetRepresentationAux P rank generators E, ?_⟩
  rw [markingForgetRepresentationAux_projection]
  exact markingScheme_surjective P rank generators E enough

end

end SHIGURE.RealizationFamilies.Quotient
