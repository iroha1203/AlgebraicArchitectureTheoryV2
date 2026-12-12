import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalAffineExtraCover
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeOrdinaryExtraLocus

/-! # The two readings on D(3) under every affine fppf refinement -/

universe v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory SchemeDescent IndependentMarkedDiagram PolynomialEvaluationChart

variable (cover : FppfCover.{0,v} (extraTestOver (T := integral) ordinaryThreeMap).left)
    (affine : ∀ j : cover.I₀, IsAffine (cover.X j))

/-- At the prescribed state basis the unit 3 persists on all members
of every affine refinement in Theorem 8.6. -/
theorem ordinaryUnit_on_cover :
    ∀ j : cover.I₀,
      letI := affine j
      letI : Algebra ℤ Γ(cover.X j, ⊤) :=
        SHIGURE.globalSectionsAlgebra (coverTest (extraTestOver (T := integral) ordinaryThreeMap) cover j)
      (((originalOrdinaryUnitDiagram.framedExtraTest (originalOrdinaryUnitTest false)).pullback
        (cover.f j)).readout).OriginalExtraConditions :=
  (originalOrdinaryUnitDiagram.originalAffineExtra_iff_of_cover (originalOrdinaryUnitTest false)
    cover affine).mp ordinaryUnit_allowed_positive.2

/-- The other frame fails on some member of every affine refinement.
Theorem 8.6 reflects validity on a cover and does not require each
individual restriction to reflect the nonunit 5. -/
theorem ordinaryUnit_fails_somewhere_on_cover :
    ∃ j : cover.I₀,
      letI := affine j
      letI : Algebra ℤ Γ(cover.X j, ⊤) :=
        SHIGURE.globalSectionsAlgebra (coverTest (extraTestOver (T := integral) ordinaryThreeMap) cover j)
      ¬ (((originalOrdinaryUnitDiagram.framedExtraTest (originalOrdinaryUnitTest true)).pullback
        (cover.f j)).readout).OriginalExtraConditions :=
  not_forall.mp (fun h => ordinaryUnit_other_frame_rejected
    ((originalOrdinaryUnitDiagram.originalAffineExtra_iff_of_cover (originalOrdinaryUnitTest true)
      cover affine).mpr h))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
