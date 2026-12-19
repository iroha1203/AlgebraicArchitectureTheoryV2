import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.DeformBasic
import Formal.SHIGURE.Part5.Diagnostics.DeformBasicTest
import Formal.SHIGURE.Part5.Diagnostics.DeformBoth
import Formal.SHIGURE.Part5.Diagnostics.DeformBothComp
import Formal.SHIGURE.Part5.Diagnostics.DeformBothDual
import Formal.SHIGURE.Part5.Diagnostics.DeformBothTest
import Formal.SHIGURE.Part5.Diagnostics.DeformInverseSquare
import Formal.SHIGURE.Part5.Diagnostics.DeformLaw
import Formal.SHIGURE.Part5.Diagnostics.DeformMixTest
import Formal.SHIGURE.Part5.Diagnostics.DeformPreimage
import Formal.SHIGURE.Part5.Diagnostics.DeformRoute
import Formal.SHIGURE.Part5.Diagnostics.DeformSeries
import Formal.SHIGURE.Part5.Diagnostics.DeformSeriesNatural
import Formal.SHIGURE.Part5.Diagnostics.DeformSquare
import Formal.SHIGURE.Part5.Diagnostics.DeformStage
import Formal.SHIGURE.Part5.Diagnostics.DeformTripDual

/-! # 定理16.22 の有限列と十分な細分の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Series

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Deformation.RoundTrip.trans_h₀_apply,
  SHIGURE.Diagnostic.Deformation.RoundTrip.trans_h₁_apply,
  SHIGURE.Diagnostic.Deformation.Both.trans_hom,
  SHIGURE.Diagnostic.Deformation.Both.trans_inv,
  SHIGURE.Diagnostic.Deformation.Both.trans_left,
  SHIGURE.Diagnostic.Deformation.Both.trans_right,
  SHIGURE.Diagnostic.Deformation.Both.pullEquiv_hom,
  SHIGURE.Diagnostic.Deformation.Both.pullEquiv_inv,
  SHIGURE.Diagnostic.Deformation.Both.pullEquiv_homotopyHomInvId,
  SHIGURE.Diagnostic.Deformation.Both.pullEquiv_homotopyInvHomId,
  SHIGURE.Diagnostic.Deformation.Series.cohomologyIso_hom,
  SHIGURE.Diagnostic.Deformation.Series.cohomologyIso_inv,
  SHIGURE.Diagnostic.Deformation.Basic,
  SHIGURE.Diagnostic.Deformation.Rename.mono,
  SHIGURE.Diagnostic.Deformation.Basic.mono,
  SHIGURE.Diagnostic.Deformation.Basic.both,
  SHIGURE.Diagnostic.Deformation.loop_step,
  SHIGURE.Diagnostic.Deformation.loop_join,
  SHIGURE.Diagnostic.Deformation.loop_reverse,
  SHIGURE.Diagnostic.Deformation.impossible_step,
  SHIGURE.Diagnostic.Deformation.bare_refinement,
  SHIGURE.Diagnostic.Deformation.missed_support,
  SHIGURE.Diagnostic.Deformation.RoundTrip,
  SHIGURE.Diagnostic.Deformation.Both,
  SHIGURE.Diagnostic.Deformation.Strong.both,
  SHIGURE.Diagnostic.Deformation.Both.symm,
  SHIGURE.Diagnostic.Deformation.Strong.both_maps,
  SHIGURE.Diagnostic.Deformation.Both.symm_maps,
  SHIGURE.Diagnostic.Deformation.RoundTrip.trans,
  SHIGURE.Diagnostic.Deformation.Both.trans,
  SHIGURE.Diagnostic.Deformation.RoundTrip.pullHomotopy,
  SHIGURE.Diagnostic.Deformation.RoundTrip.pullHomotopy_one,
  SHIGURE.Diagnostic.Deformation.RoundTrip.pullHomotopy_two,
  SHIGURE.Diagnostic.Deformation.Both.pullEquiv,
  SHIGURE.Diagnostic.Deformation.loop_both,
  SHIGURE.Diagnostic.Deformation.loop_trip_failure,
  SHIGURE.Diagnostic.Deformation.inverse_square,
  SHIGURE.Diagnostic.Deformation.Route.both_nil,
  SHIGURE.Diagnostic.Deformation.Route.both_move,
  SHIGURE.Diagnostic.Deformation.Route.both_refine,
  SHIGURE.Diagnostic.Deformation.Route.both_back,
  SHIGURE.Diagnostic.Deformation.Route.regionBoth,
  SHIGURE.Diagnostic.Deformation.Route.lawBoth,
  SHIGURE.Diagnostic.Deformation.Route.lawEquiv,
  SHIGURE.Diagnostic.Deformation.Route.lawIso,
  SHIGURE.Diagnostic.Deformation.loop_series,
  SHIGURE.Diagnostic.Deformation.impossible_series,
  SHIGURE.Diagnostic.Deformation.Sample.start,
  SHIGURE.Diagnostic.Deformation.Sample.fine,
  SHIGURE.Diagnostic.Deformation.Sample.split,
  SHIGURE.Diagnostic.Deformation.Sample.route,
  SHIGURE.Diagnostic.Deformation.Sample.iso,
  SHIGURE.Diagnostic.Deformation.Sample.no_empty,
  SHIGURE.Diagnostic.Deformation.inverseSupport,
  SHIGURE.Diagnostic.Deformation.inverseSupport_eq,
  SHIGURE.Diagnostic.Deformation.inverse_mono,
  SHIGURE.Diagnostic.Deformation.inverse_visible,
  SHIGURE.Diagnostic.Deformation.inherited,
  SHIGURE.Diagnostic.Deformation.inherited_eq,
  SHIGURE.Diagnostic.Deformation.inverseNames,
  SHIGURE.Diagnostic.Deformation.inverseNames_val,
  SHIGURE.Diagnostic.Deformation.Route,
  SHIGURE.Diagnostic.Deformation.Stage.moveBoth,
  SHIGURE.Diagnostic.Deformation.Stage.finerBoth,
  SHIGURE.Diagnostic.Deformation.Route.both,
  SHIGURE.Diagnostic.Deformation.Route.nonempty_iff,
  SHIGURE.Diagnostic.Deformation.Series,
  SHIGURE.Diagnostic.Deformation.Series.mono,
  SHIGURE.Diagnostic.Deformation.Series.both,
  SHIGURE.Diagnostic.Deformation.Series.both_nil,
  SHIGURE.Diagnostic.Deformation.Series.both_cons,
  SHIGURE.Diagnostic.Deformation.Series.cohomologyIso,
  SHIGURE.Diagnostic.Deformation.Both.trans_square,
  SHIGURE.Diagnostic.Deformation.Series.square,
  SHIGURE.Diagnostic.Deformation.Chain.ext_maps,
  SHIGURE.Diagnostic.Deformation.Chain.assoc,
  SHIGURE.Diagnostic.Deformation.Chain.square,
  SHIGURE.Diagnostic.Deformation.Strong.square,
  SHIGURE.Diagnostic.Deformation.Basic.square,
  SHIGURE.Diagnostic.Deformation.Stage,
  SHIGURE.Diagnostic.Deformation.Stage.region,
  SHIGURE.Diagnostic.Deformation.Stage.selected,
  SHIGURE.Diagnostic.Deformation.Stage.selected_none,
  SHIGURE.Diagnostic.Deformation.Stage.selected_some,
  SHIGURE.Diagnostic.Deformation.Stage.move,
  SHIGURE.Diagnostic.Deformation.Stage.selected_move,
  SHIGURE.Diagnostic.Deformation.Stage.finer,
  SHIGURE.Diagnostic.Deformation.Stage.selected_finer,
  SHIGURE.Diagnostic.Deformation.Stage.move_data,
  SHIGURE.Diagnostic.Deformation.Stage.finer_data,
  SHIGURE.Diagnostic.Deformation.RoundTrip.pull_hom₀,
  SHIGURE.Diagnostic.Deformation.RoundTrip.pull_hom₁,
  SHIGURE.Diagnostic.Deformation.RoundTrip.pull_hom₂
]

end SHIGURE.AxiomAudit.Part5Series

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Series
