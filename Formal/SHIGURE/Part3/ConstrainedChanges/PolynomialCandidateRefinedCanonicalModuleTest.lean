import Formal.SHIGURE.Part2.Families.StructuredOperationDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedPairwiseModuleTest

/-! # Literal overlaps of canonical fppf module comparisons -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies

variable {X : Scheme.{u}} (R : FppfCover.{u,u} X)
    (M N : X.Modules) (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (maps : ∀ i, (Scheme.Modules.pullback (R.f i)).obj M ⟶ (Scheme.Modules.pullback (R.f i)).obj N)

/-- Specializing native all-test transitions to the geometric overlaps
uses the same two canonical descent data and the same underlying maps. -/
theorem canonicalModuleTests_pairwise
    (h : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : R.I₀}
        (f : Y ⟶ R.X i) (g : Y ⟶ R.X j) (hf : f ≫ R.f i = q) (hg : g ≫ R.f j = q),
      (Scheme.Modules.pullback f).map (maps i) ≫ canonicalModuleTransition R N hN q f g hf hg =
        canonicalModuleTransition R M hM q f g hf hg ≫ (Scheme.Modules.pullback g).map (maps j)) :
    PolynomialModuleMarksPairwise R ((fppfModuleComparison R).obj ⟨M, hM⟩)
      ((fppfModuleComparison R).obj ⟨N, hN⟩) maps :=
  moduleTests_pairwise R ((fppfModuleComparison R).obj ⟨M, hM⟩)
    ((fppfModuleComparison R).obj ⟨N, hN⟩) maps
    (fun {Y} q {i j} f g hf hg => @h Y q i j f g hf hg)

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
