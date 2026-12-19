import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.ImageApplication
import Formal.SHIGURE.Part5.Diagnostics.ImageCases
import Formal.SHIGURE.Part5.Diagnostics.ImageCoefficients
import Formal.SHIGURE.Part5.Diagnostics.ImageCompatible
import Formal.SHIGURE.Part5.Diagnostics.ImageComponent
import Formal.SHIGURE.Part5.Diagnostics.ImageFactor
import Formal.SHIGURE.Part5.Diagnostics.ImageGamma
import Formal.SHIGURE.Part5.Diagnostics.ImageIndices
import Formal.SHIGURE.Part5.Diagnostics.ImageInjective
import Formal.SHIGURE.Part5.Diagnostics.ImageMaps
import Formal.SHIGURE.Part5.Diagnostics.ImageMiddle
import Formal.SHIGURE.Part5.Diagnostics.ImageMixedExample
import Formal.SHIGURE.Part5.Diagnostics.ImagePartition
import Formal.SHIGURE.Part5.Diagnostics.ImagePhi
import Formal.SHIGURE.Part5.Diagnostics.ImagePoint
import Formal.SHIGURE.Part5.Diagnostics.ImagePointFactor
import Formal.SHIGURE.Part5.Diagnostics.ImagePointFiber
import Formal.SHIGURE.Part5.Diagnostics.ImageSource
import Formal.SHIGURE.Part5.Diagnostics.ImageSurjective
import Formal.SHIGURE.Part5.Diagnostics.ImageTarget
import Formal.SHIGURE.Part5.Diagnostics.ImageTotal

/-! # 構成16.5 の局所ファイバーと順像係数の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ImageFiber

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Input.component_decompose,
  SHIGURE.Diagnostic.Input.restrict_decompose,
  SHIGURE.Diagnostic.Image.cancel_cases,
  SHIGURE.Diagnostic.Image.face_cases,
  SHIGURE.Diagnostic.Image.G0,
  SHIGURE.Diagnostic.Image.G1,
  SHIGURE.Diagnostic.Image.G2,
  SHIGURE.Diagnostic.Image.equiv0,
  SHIGURE.Diagnostic.Image.equiv1,
  SHIGURE.Diagnostic.Image.equiv2,
  SHIGURE.Diagnostic.Image.equiv0_apply,
  SHIGURE.Diagnostic.Image.equiv1_apply,
  SHIGURE.Diagnostic.Image.equiv2_apply,
  SHIGURE.Diagnostic.Image.equiv0_symm_apply,
  SHIGURE.Diagnostic.Image.equiv1_symm_apply,
  SHIGURE.Diagnostic.Image.equiv2_symm_apply,
  SHIGURE.Diagnostic.Image.pullSrc,
  SHIGURE.Diagnostic.Image.pullTgt,
  SHIGURE.Diagnostic.Image.pull01,
  SHIGURE.Diagnostic.Image.pull02,
  SHIGURE.Diagnostic.Image.pull12,
  SHIGURE.Diagnostic.Image.pullSrc_apply,
  SHIGURE.Diagnostic.Image.pullTgt_apply,
  SHIGURE.Diagnostic.Image.pull01_apply,
  SHIGURE.Diagnostic.Image.pull02_apply,
  SHIGURE.Diagnostic.Image.pull12_apply,
  SHIGURE.Diagnostic.Image.pull_v0,
  SHIGURE.Diagnostic.Image.pull_v1,
  SHIGURE.Diagnostic.Image.pull_v2,
  SHIGURE.Diagnostic.Image.equiv1_d0,
  SHIGURE.Diagnostic.Image.equiv2_d1,
  SHIGURE.Diagnostic.Image.mark_collapse,
  SHIGURE.Diagnostic.Image.sendEdge_mixed,
  SHIGURE.Diagnostic.Image.sendEdge_cancel,
  SHIGURE.Diagnostic.Image.factor_compatible,
  SHIGURE.Diagnostic.Image.Component,
  SHIGURE.Diagnostic.Image.part,
  SHIGURE.Diagnostic.Image.part_surjective,
  SHIGURE.Diagnostic.Image.finite_component,
  SHIGURE.Diagnostic.Image.part_edge,
  SHIGURE.Diagnostic.Image.onComponent,
  SHIGURE.Diagnostic.Image.onComponent_part,
  SHIGURE.Diagnostic.Image.sendEdge,
  SHIGURE.Diagnostic.Image.sendEdge_none,
  SHIGURE.Diagnostic.Image.sendEdge_some,
  SHIGURE.Diagnostic.Image.sendFace,
  SHIGURE.Diagnostic.Image.sendFace_none,
  SHIGURE.Diagnostic.Image.sendFace_some,
  SHIGURE.Diagnostic.Image.factor,
  SHIGURE.Diagnostic.Image.factor_project,
  SHIGURE.Diagnostic.Image.other,
  SHIGURE.Diagnostic.Image.other_left,
  SHIGURE.Diagnostic.Image.other_right,
  SHIGURE.Diagnostic.Image.gamma,
  SHIGURE.Diagnostic.Image.VerticalEdge,
  SHIGURE.Diagnostic.Image.HorizontalEdge,
  SHIGURE.Diagnostic.Image.VerticalFace,
  SHIGURE.Diagnostic.Image.MixedFace,
  SHIGURE.Diagnostic.Image.HorizontalFace,
  SHIGURE.Diagnostic.Image.vertical_iff,
  SHIGURE.Diagnostic.Image.OverVertex,
  SHIGURE.Diagnostic.Image.OverEdge,
  SHIGURE.Diagnostic.Image.Psi,
  SHIGURE.Diagnostic.Image.OverMixed,
  SHIGURE.Diagnostic.Image.mixed_cases,
  SHIGURE.Diagnostic.Image.eps_zero_injective,
  SHIGURE.Diagnostic.Image.eps_one_injective,
  SHIGURE.Diagnostic.Image.eps_two_injective,
  SHIGURE.Diagnostic.Image.eps_injective,
  SHIGURE.Diagnostic.Image.direct,
  SHIGURE.Diagnostic.Image.eta,
  SHIGURE.Diagnostic.Image.eps,
  SHIGURE.Diagnostic.Image.original,
  SHIGURE.Diagnostic.Image.decompose,
  SHIGURE.Diagnostic.Image.eta_zero,
  SHIGURE.Diagnostic.Image.eta_one,
  SHIGURE.Diagnostic.Image.eta_two,
  SHIGURE.Diagnostic.Image.eps_zero,
  SHIGURE.Diagnostic.Image.eps_one,
  SHIGURE.Diagnostic.Image.eps_two,
  SHIGURE.Diagnostic.Image.side01,
  SHIGURE.Diagnostic.Image.side02,
  SHIGURE.Diagnostic.Image.side12,
  SHIGURE.Diagnostic.Image.v0,
  SHIGURE.Diagnostic.Image.v1,
  SHIGURE.Diagnostic.Image.v2,
  SHIGURE.Diagnostic.Image.middle,
  SHIGURE.Diagnostic.Image.project,
  SHIGURE.Diagnostic.Image.project_compatible,
  SHIGURE.Diagnostic.Image.MixedExample.cut,
  SHIGURE.Diagnostic.Image.MixedExample.monotone_cut,
  SHIGURE.Diagnostic.Image.MixedExample.triangle,
  SHIGURE.Diagnostic.Image.MixedExample.bridge,
  SHIGURE.Diagnostic.Image.MixedExample.collapse_01,
  SHIGURE.Diagnostic.Image.MixedExample.collapse_12,
  SHIGURE.Diagnostic.Image.edgePartition,
  SHIGURE.Diagnostic.Image.edgePartition_apply_vertical,
  SHIGURE.Diagnostic.Image.edgePartition_apply_horizontal,
  SHIGURE.Diagnostic.Image.facePartition,
  SHIGURE.Diagnostic.Image.facePartition_apply_vertical,
  SHIGURE.Diagnostic.Image.facePartition_apply_mixed,
  SHIGURE.Diagnostic.Image.facePartition_apply_horizontal,
  SHIGURE.Diagnostic.Image.OverVertical,
  SHIGURE.Diagnostic.Image.OverFace,
  SHIGURE.Diagnostic.Image.phi,
  SHIGURE.Diagnostic.Image.Point.cells,
  SHIGURE.Diagnostic.Image.Point.collapse,
  SHIGURE.Diagnostic.Image.Point.compatible,
  SHIGURE.Diagnostic.Image.Point.coarse,
  SHIGURE.Diagnostic.Image.Point.supports,
  SHIGURE.Diagnostic.Image.Point.comparison,
  SHIGURE.Diagnostic.Image.Point.vertical,
  SHIGURE.Diagnostic.Image.Point.vertices,
  SHIGURE.Diagnostic.Image.Point.edges,
  SHIGURE.Diagnostic.Image.Point.no_links,
  SHIGURE.Diagnostic.Image.Point.no_tiles,
  SHIGURE.Diagnostic.Image.Point.one_vertex,
  SHIGURE.Diagnostic.Image.Point.factor_ok,
  SHIGURE.Diagnostic.Image.Point.factor_edges,
  SHIGURE.Diagnostic.Image.Point.epsilon,
  SHIGURE.Diagnostic.Image.Point.fiber,
  SHIGURE.Diagnostic.Image.Point.fiber_ends,
  SHIGURE.Diagnostic.Image.Point.center,
  SHIGURE.Diagnostic.Image.Point.fiber_connected,
  SHIGURE.Diagnostic.Image.src,
  SHIGURE.Diagnostic.Image.src_part,
  SHIGURE.Diagnostic.Image.factor_v_surjective,
  SHIGURE.Diagnostic.Image.factor_e_surjective,
  SHIGURE.Diagnostic.Image.factor_f_surjective,
  SHIGURE.Diagnostic.Image.tgt,
  SHIGURE.Diagnostic.Image.tgt_part,
  SHIGURE.Diagnostic.Image.Verts,
  SHIGURE.Diagnostic.Image.Links,
  SHIGURE.Diagnostic.Image.Tiles,
  SHIGURE.Diagnostic.Image.mark,
  SHIGURE.Diagnostic.Image.start,
  SHIGURE.Diagnostic.Image.finish,
  SHIGURE.Diagnostic.Image.mark_eq,
  SHIGURE.Diagnostic.Image.link,
  SHIGURE.Diagnostic.Image.start_link,
  SHIGURE.Diagnostic.Image.finish_link
]

end SHIGURE.AxiomAudit.Part5ImageFiber

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ImageFiber
