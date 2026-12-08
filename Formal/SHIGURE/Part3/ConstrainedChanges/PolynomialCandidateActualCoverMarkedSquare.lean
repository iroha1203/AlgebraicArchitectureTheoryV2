import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverMapCompatibility

/-! # Faithful reflection of actual named compatibility equations -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

/-- The same two original composite carrier maps agree globally iff their
actual pullbacks agree on the fppf family. This applies to named fixed
marks, shared carriers and retained parameter sections. -/
theorem actualCoverMap_eq_iff {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {M N : X.Modules} (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (H K : M ⟶ N) :
    H = K ↔ ∀ j, (Scheme.Modules.pullback (cover.f j)).map H =
      (Scheme.Modules.pullback (cover.f j)).map K :=
  ⟨fun eq j => congrArg (fun h => (Scheme.Modules.pullback (cover.f j)).map h) eq,
    quasiCoherentMap_eq_of_fppf cover hM hN⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
