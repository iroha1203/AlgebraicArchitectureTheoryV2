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

variable {X : Scheme.{u}} {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
    (a : Interpretation S T) (cover : FppfCover.{u,v} X)

/-- The canonical source and target squares for a family of carrier maps
on the original fppf cover. -/
def ActualCoverMapCompatible
    (map : ∀ j, SheafPolynomialCarrierMaps a (A.pullback (cover.f j)) (B.pullback (cover.f j))) : Prop :=
  ∀ s {Y : Scheme.{u}} (q : Y ⟶ X) {j k : cover.I₀}
    (p : Y ⟶ cover.X j) (r : Y ⟶ cover.X k)
    (hp : p ≫ cover.f j = q) (hr : r ≫ cover.f k = q),
    (Scheme.Modules.pullback p).map (map j s) ≫
        canonicalModuleTransition cover (B.str.carrier (a.onSort s))
          (B.carrierRank (a.onSort s)).1.quasiCoherent q p r hp hr =
      canonicalModuleTransition cover (A.str.carrier s)
          (A.carrierRank s).1.quasiCoherent q p r hp hr ≫
        (Scheme.Modules.pullback r).map (map k s)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
