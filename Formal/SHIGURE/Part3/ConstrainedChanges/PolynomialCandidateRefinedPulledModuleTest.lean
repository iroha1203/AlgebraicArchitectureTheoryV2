import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverMapCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedCanonicalModuleTest

/-! # Literal overlap squares of an original pulled module arrow -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open PolynomialCandidateIndependent RealizationFamilies

/-- The same canonical transition formula extends each literal
geometric overlap square to every actual two-lift test. -/
theorem canonicalModulePairwise_comm {X Y : Scheme.{u}} (R : FppfCover.{u,u} X)
    {M N : X.Modules} (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (maps : ∀ i, (Scheme.Modules.pullback (R.f i)).obj M ⟶ (Scheme.Modules.pullback (R.f i)).obj N)
    (h : PolynomialModuleMarksPairwise R ((fppfModuleComparison R).obj ⟨M, hM⟩)
      ((fppfModuleComparison R).obj ⟨N, hN⟩) maps)
    (q : Y ⟶ X) {i j : R.I₀} (f : Y ⟶ R.X i) (g : Y ⟶ R.X j)
    (hf : f ≫ R.f i = q) (hg : g ≫ R.f j = q) :
    (Scheme.Modules.pullback f).map (maps i) ≫ canonicalModuleTransition R N hN q f g hf hg =
      canonicalModuleTransition R M hM q f g hf hg ≫ (Scheme.Modules.pullback g).map (maps j) :=
  polynomialModuleMarks_comm_of_pullbacks R ((fppfModuleComparison R).obj ⟨M, hM⟩)
    ((fppfModuleComparison R).obj ⟨N, hN⟩) maps h q f g hf hg

/-- An actual global arrow gives precisely the geometric pairwise
squares of the canonical two descent data for the original cover. -/
theorem pulledModuleMap_pairwise {X : Scheme.{u}} (R : FppfCover.{u,u} X)
    {M N : X.Modules} (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (H : M ⟶ N) :
    PolynomialModuleMarksPairwise R ((fppfModuleComparison R).obj ⟨M, hM⟩)
      ((fppfModuleComparison R).obj ⟨N, hN⟩) (fun i => (Scheme.Modules.pullback (R.f i)).map H) :=
  canonicalModuleTests_pairwise R M N hM hN (fun i => (Scheme.Modules.pullback (R.f i)).map H)
    (fun {_} q {_ _} f g hf hg => actualCoverModuleMap_comm R hM hN H q f g hf hg)

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
