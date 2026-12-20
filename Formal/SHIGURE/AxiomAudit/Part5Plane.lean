import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Geometry.PlaneComparison
import Formal.SHIGURE.Part5.Geometry.PlaneObstruction
import Formal.SHIGURE.Part5.Geometry.PlanePoints
import Formal.SHIGURE.Part5.Geometry.PlaneRealization

/-! # 命題D.5・定理16.27 の二変数の非存在の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Plane

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Plane.exists_unequal,
  SHIGURE.Diagnostic.Plane.exists_unequal_perfect,
  SHIGURE.Diagnostic.Plane.not_upperSemicontinuous,
  SHIGURE.Diagnostic.Plane.no_pseudoCoherent,
  SHIGURE.Diagnostic.Plane.no_perfect,
  SHIGURE.Diagnostic.Plane.Coord,
  SHIGURE.Diagnostic.Plane.generic,
  SHIGURE.Diagnostic.Plane.origin,
  SHIGURE.Diagnostic.Plane.specializes,
  SHIGURE.Diagnostic.Plane.beta,
  SHIGURE.Diagnostic.Plane.beta_generic,
  SHIGURE.Diagnostic.Plane.beta_origin,
  SHIGURE.Diagnostic.Plane.presentation,
  SHIGURE.Diagnostic.Plane.readout_edges,
  SHIGURE.Diagnostic.Plane.readout_full,
  SHIGURE.Diagnostic.Plane.finrank_indicator
]

end SHIGURE.AxiomAudit.Part5Plane

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Plane
