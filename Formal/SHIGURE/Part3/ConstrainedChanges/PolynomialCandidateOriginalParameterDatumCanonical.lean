import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumHom

/-! # Morphisms out of an actual canonical module comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

variable {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {M : X.Modules} (qc : IsQuasiCoherentModule M)
    (B : FppfModuleDescentData cover)
    (m : ∀ r, (Scheme.Modules.pullback (cover.f r)).obj M ⟶ (B.obj r).obj)

/-- The square for the actual canonical transition from a chosen
quasi-coherent global source, with a fixed target descent datum. -/
abbrev CanonicalModuleDatumCompatible :=
  ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
    (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l) (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q),
      (Scheme.Modules.pullback a).map (m r) ≫ (B.hom q a b ha hb).hom =
        canonicalModuleTransition cover M qc q a b ha hb ≫ (Scheme.Modules.pullback b).map (m l)

variable (compatible : CanonicalModuleDatumCompatible cover qc B m)

/-- Convert the native canonical squares into the actual morphism of
module descent data, at the abstract quasi-coherent source. -/
def fppfModuleDatumHomFromQC :
    (fppfModuleComparison cover).obj ⟨M, qc⟩ ⟶ B :=
  fppfModuleDatumHomOfNative cover ((fppfModuleComparison cover).obj ⟨M, qc⟩) B m compatible

/-- This conversion retains the original maps on the native modules. -/
theorem fppfModuleDatumHomFromQC_on_member (r : cover.I₀) :
    ((fppfModuleDatumHomFromQC cover qc B m compatible).hom r).hom = m r := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
