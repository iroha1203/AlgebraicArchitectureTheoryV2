import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumCanonical

/-! # A canonical module descent morphism with its native readout -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

/-- The canonical source and the native module square determine an actual
whole morphism of descent data with every prescribed component. -/
theorem canonicalModuleDatum_existsHom {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {M : X.Modules} (qc : IsQuasiCoherentModule M)
    (B : FppfModuleDescentData cover)
    (m : ∀ r, (Scheme.Modules.pullback (cover.f r)).obj M ⟶ (B.obj r).obj)
    (compatible : CanonicalModuleDatumCompatible cover qc B m) :
    ∃ g : (fppfModuleComparison cover).obj ⟨M, qc⟩ ⟶ B,
      ∀ r : cover.I₀, (g.hom r).hom = m r :=
  ⟨fppfModuleDatumHomFromQC cover qc B m compatible,
    fppfModuleDatumHomFromQC_on_member cover qc B m compatible⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
