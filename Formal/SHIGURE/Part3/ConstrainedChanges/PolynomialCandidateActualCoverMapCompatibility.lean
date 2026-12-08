import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangeComparisons
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangePullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentCarrierComparison

/-! # Actual cover compatibility for original module maps -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies PolynomialRealizations

/-- An actual module map commutes with the canonical transitions along the
original cover. Its arrow is arbitrary and need not be invertible. -/
theorem actualCoverModuleMap_comm {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {M N : X.Modules} (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (H : M ⟶ N) (q : Y ⟶ X) {r l : cover.I₀} (p : Y ⟶ cover.X r) (b : Y ⟶ cover.X l)
    (hp : p ≫ cover.f r = q) (hb : b ≫ cover.f l = q) :
    (Scheme.Modules.pullback p).map ((Scheme.Modules.pullback (cover.f r)).map H) ≫
        canonicalModuleTransition cover N hN q p b hp hb =
      canonicalModuleTransition cover M hM q p b hp hb ≫
        (Scheme.Modules.pullback b).map ((Scheme.Modules.pullback (cover.f l)).map H) := by
  let H' : (⟨M, hM⟩ : quasiCoherentModulesPseudofunctor.obj (.mk (op X))) ⟶ ⟨N, hN⟩ :=
    ObjectProperty.homMk H
  exact moduleDatumMap_comm cover ((fppfModuleComparison cover).map H') q p b hp hb

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
