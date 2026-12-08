import Formal.SHIGURE.Part2.MinimalScheme.HomBundle
import Formal.SHIGURE.Part2.Marked.AffineMarkedSchemeComparison

/-!
# A prescribed-rank carrier has an actual affine frame near each point

## Implementation notes

Use the module sheaf of the actual affine coordinate ring and its free basis. This produces
the frame at the specified rank. A chart isomorphism with an unlabelled locally free module
would lose the chosen basis needed later for the matrix readout.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

variable {X : Scheme.{u}} (M : X.Modules) (n : ℕ)

/-- The coefficient basis on an actual affine neighborhood gives the free
module-sheaf frame on its spectrum, with the native pullback as target. -/
theorem exists_affineCoverCarrierFrame (rank : IsFiniteLocallyFreeOfRank M n) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty (Marked.freeModuleSheaf (Spec (.of Γ(X, U.1))) n ≅
        (Scheme.Modules.pullback U.property.fromSpec).obj M) := by
  obtain ⟨U, hx, ⟨basis⟩⟩ := MinimalScheme.exists_affineCoefficientBasis_of_rank M n rank x
  obtain ⟨N, ⟨presentation⟩, _⟩ := rank.2 U
  let R := Γ(X, U.1)
  let sections := affinePresentationSectionsIso U.property M N presentation
  let free : ModuleCat.of R (Fin n → R) ≅ N :=
    basis.equivFun.symm.toModuleIso ≪≫ sections.symm
  exact ⟨U, hx, ⟨Marked.freeModuleSheafAffineIso (.of R) n ≪≫
    (tilde.functor R).mapIso free ≪≫ presentation ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app M⟩⟩

end SHIGURE.PolynomialRealizations
