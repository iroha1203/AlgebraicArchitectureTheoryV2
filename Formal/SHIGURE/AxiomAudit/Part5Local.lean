import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.LocalCharacter
import Formal.SHIGURE.Part5.Diagnostics.LocalCircuit
import Formal.SHIGURE.Part5.Diagnostics.LocalCoker
import Formal.SHIGURE.Part5.Diagnostics.LocalDual
import Formal.SHIGURE.Part5.Diagnostics.LocalLift
import Formal.SHIGURE.Part5.Diagnostics.LocalMiddle
import Formal.SHIGURE.Part5.Diagnostics.LocalNaturality
import Formal.SHIGURE.Part5.Diagnostics.LocalPair
import Formal.SHIGURE.Part5.Diagnostics.LocalPi
import Formal.SHIGURE.Part5.Diagnostics.LocalProjection
import Formal.SHIGURE.Part5.Diagnostics.LocalRelation
import Formal.SHIGURE.Part5.Diagnostics.LocalSum
import Formal.SHIGURE.Part5.Diagnostics.LocalTest
import Formal.SHIGURE.Part5.Diagnostics.LocalUp
import Formal.SHIGURE.Part5.Diagnostics.LocalVertical

/-! # 定理16.6 の局所ファイバーと適合空間の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Local

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Image.relationEquiv_class,
  SHIGURE.Diagnostic.Image.R_ext,
  SHIGURE.Diagnostic.Image.relationEquiv_iff,
  SHIGURE.Diagnostic.Image.Point.unitClosed,
  SHIGURE.Diagnostic.Image.Point.unitCompatible,
  SHIGURE.Diagnostic.Image.Point.unit_circuit,
  SHIGURE.Diagnostic.Image.Point.unit_ne,
  SHIGURE.Diagnostic.Image.fromW,
  SHIGURE.Diagnostic.Image.fromW_θ,
  SHIGURE.Diagnostic.Image.fromW_surjective,
  SHIGURE.Diagnostic.Image.ker_fromW,
  SHIGURE.Diagnostic.Image.cokerEquiv,
  SHIGURE.Diagnostic.Image.cokerEquiv_θ,
  SHIGURE.Diagnostic.Image.dual_relation,
  SHIGURE.Diagnostic.Image.equivDual,
  SHIGURE.Diagnostic.Image.equivDual_cls,
  SHIGURE.Diagnostic.Image.cell_dual_zero,
  SHIGURE.Diagnostic.Image.liftEquiv,
  SHIGURE.Diagnostic.Image.liftEquiv_classOf,
  SHIGURE.Diagnostic.Image.toClosed,
  SHIGURE.Diagnostic.Image.Middle,
  SHIGURE.Diagnostic.Image.cls,
  SHIGURE.Diagnostic.Image.cls_surjective,
  SHIGURE.Diagnostic.Image.cls_zero,
  SHIGURE.Diagnostic.Image.cls_eq,
  SHIGURE.Diagnostic.Image.downEquiv,
  SHIGURE.Diagnostic.Image.map_κ_range,
  SHIGURE.Diagnostic.Image.pullAnnihilator,
  SHIGURE.Diagnostic.Image.pullAnnihilator_apply,
  SHIGURE.Diagnostic.Image.pullR,
  SHIGURE.Diagnostic.Image.pullR_apply,
  SHIGURE.Diagnostic.Image.pullQ,
  SHIGURE.Diagnostic.Image.pullQ_apply,
  SHIGURE.Diagnostic.Image.relationEquiv_natural,
  SHIGURE.Diagnostic.Image.CΦ,
  SHIGURE.Diagnostic.Image.pairingΦ,
  SHIGURE.Diagnostic.Image.pairingΦ_class,
  SHIGURE.Diagnostic.Image.U,
  SHIGURE.Diagnostic.Image.pairingW,
  SHIGURE.Diagnostic.Image.pairingW_lof,
  SHIGURE.Diagnostic.Image.splitEv_mem_ker,
  SHIGURE.Diagnostic.Image.equivPi,
  SHIGURE.Diagnostic.Image.equivPi_vClass,
  SHIGURE.Diagnostic.Image.j,
  SHIGURE.Diagnostic.Image.j_vClass,
  SHIGURE.Diagnostic.Image.j_surjective,
  SHIGURE.Diagnostic.Image.ker_j,
  SHIGURE.Diagnostic.Image.κDual,
  SHIGURE.Diagnostic.Image.κDual_apply,
  SHIGURE.Diagnostic.Image.R,
  SHIGURE.Diagnostic.Image.mem_R,
  SHIGURE.Diagnostic.Image.kernelAnnihilator,
  SHIGURE.Diagnostic.Image.kernelAnnihilator_apply,
  SHIGURE.Diagnostic.Image.compatPair,
  SHIGURE.Diagnostic.Image.compatPair_apply,
  SHIGURE.Diagnostic.Image.dualL,
  SHIGURE.Diagnostic.Image.dualL_class,
  SHIGURE.Diagnostic.Image.relationEquiv,
  SHIGURE.Diagnostic.Image.relationEquiv_apply,
  SHIGURE.Diagnostic.Image.coordinates,
  SHIGURE.Diagnostic.Image.coordinates_symm_apply,
  SHIGURE.Diagnostic.Image.W,
  SHIGURE.Diagnostic.Image.θ,
  SHIGURE.Diagnostic.Image.θ_apply,
  SHIGURE.Diagnostic.Image.κ,
  SHIGURE.Diagnostic.Image.κ_apply,
  SHIGURE.Diagnostic.Image.κ_at,
  SHIGURE.Diagnostic.Image.Point.circuit,
  SHIGURE.Diagnostic.Image.Point.circuit_one,
  SHIGURE.Diagnostic.Image.Point.vClass_ne,
  SHIGURE.Diagnostic.Image.Point.lClass_ne,
  SHIGURE.Diagnostic.Image.Point.κ₀_zero,
  SHIGURE.Diagnostic.Image.dualUp,
  SHIGURE.Diagnostic.Image.upEval,
  SHIGURE.Diagnostic.Image.upEval_class,
  SHIGURE.Diagnostic.Image.vertical_zero,
  SHIGURE.Diagnostic.Image.HV,
  SHIGURE.Diagnostic.Image.HL,
  SHIGURE.Diagnostic.Image.equivL,
  SHIGURE.Diagnostic.Image.vClass,
  SHIGURE.Diagnostic.Image.lClass,
  SHIGURE.Diagnostic.Image.cycleD,
  SHIGURE.Diagnostic.Image.cycleD_apply,
  SHIGURE.Diagnostic.Image.κ₀,
  SHIGURE.Diagnostic.Image.κ₀_apply,
  SHIGURE.Diagnostic.Image.cycleL,
  SHIGURE.Diagnostic.Image.cycleL_apply,
  SHIGURE.Diagnostic.Image.HΦ,
  SHIGURE.Diagnostic.Image.equivΦ
]

end SHIGURE.AxiomAudit.Part5Local

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Local
