import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.StrongLiftBijective
import Formal.SHIGURE.Part4.Ariadne.StrongLiftData
import Formal.SHIGURE.Part4.Ariadne.StrongLiftDifference
import Formal.SHIGURE.Part4.Ariadne.StrongLiftExample
import Formal.SHIGURE.Part4.Ariadne.StrongLiftFactor
import Formal.SHIGURE.Part4.Ariadne.StrongLiftKernel
import Formal.SHIGURE.Part4.Ariadne.StrongLiftPath
import Formal.SHIGURE.Part4.Ariadne.StrongLiftTransport

/-! # Kernel audit for vertical transport and strong lifts in Setting 11.1 -/

namespace SHIGURE.AxiomAudit.Part4StrongLift

/-- The Section 11.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.precompLift,
  SHIGURE.Ariadne.precompLift_val,
  SHIGURE.Ariadne.strong_iff,
  SHIGURE.Ariadne.Strong,
  SHIGURE.Ariadne.Vertical,
  SHIGURE.Ariadne.arrow,
  SHIGURE.Ariadne.map_arrow,
  SHIGURE.Ariadne.arrow_mul,
  SHIGURE.Ariadne.arrow_injective,
  SHIGURE.Ariadne.Strong.difference,
  SHIGURE.Ariadne.Strong.first,
  SHIGURE.Ariadne.Strong.kernel_difference,
  SHIGURE.Ariadne.TerminalExample.source,
  SHIGURE.Ariadne.TerminalExample.collapse,
  SHIGURE.Ariadne.TerminalExample.edge,
  SHIGURE.Ariadne.TerminalExample.strong,
  SHIGURE.Ariadne.TerminalExample.projected,
  SHIGURE.Ariadne.TerminalExample.loop,
  SHIGURE.Ariadne.TerminalExample.source_comm,
  SHIGURE.Ariadne.TerminalExample.target_unique,
  SHIGURE.Ariadne.TerminalExample.not_injective,
  SHIGURE.Ariadne.TerminalExample.not_strong_const,
  SHIGURE.Ariadne.Strong.factor,
  SHIGURE.Ariadne.Strong.cancel,
  SHIGURE.Ariadne.Strong.comp,
  SHIGURE.Ariadne.Strong.iso,
  SHIGURE.Ariadne.projection,
  SHIGURE.Ariadne.projection_arrow,
  SHIGURE.Ariadne.vertical_le_comp,
  SHIGURE.Ariadne.inclusion,
  SHIGURE.Ariadne.inclusion_arrow,
  SHIGURE.Ariadne.inclusion_injective,
  SHIGURE.Ariadne.projection_inclusion,
  SHIGURE.Ariadne.mem_ker_projection_iff,
  SHIGURE.Ariadne.verticalEquivKer,
  SHIGURE.Ariadne.verticalEquivKer_apply_val,
  SHIGURE.Ariadne.Strong.transport_id,
  SHIGURE.Ariadne.Strong.transport_comp,
  SHIGURE.Ariadne.Strong.exists_transport,
  SHIGURE.Ariadne.Strong.cancel_vertical,
  SHIGURE.Ariadne.Strong.transport,
  SHIGURE.Ariadne.Strong.transport_spec,
  SHIGURE.Ariadne.Strong.transport_inclusion
]

end SHIGURE.AxiomAudit.Part4StrongLift

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4StrongLift
