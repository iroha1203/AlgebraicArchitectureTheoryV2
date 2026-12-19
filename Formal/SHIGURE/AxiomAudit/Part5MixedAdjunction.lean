import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.MixedApply
import Formal.SHIGURE.Part5.Transport.MixedBase
import Formal.SHIGURE.Part5.Transport.MixedCanonical
import Formal.SHIGURE.Part5.Transport.MixedCoefficients
import Formal.SHIGURE.Part5.Transport.MixedCoherence
import Formal.SHIGURE.Part5.Transport.MixedComparison
import Formal.SHIGURE.Part5.Transport.MixedCoordinates
import Formal.SHIGURE.Part5.Transport.MixedDelta
import Formal.SHIGURE.Part5.Transport.MixedExample
import Formal.SHIGURE.Part5.Transport.MixedHorizontal
import Formal.SHIGURE.Part5.Transport.MixedInterpretations
import Formal.SHIGURE.Part5.Transport.MixedNames
import Formal.SHIGURE.Part5.Transport.MixedOperation
import Formal.SHIGURE.Part5.Transport.MixedPaste
import Formal.SHIGURE.Part5.Transport.MixedPaths
import Formal.SHIGURE.Part5.Transport.MixedRename
import Formal.SHIGURE.Part5.Transport.MixedRenameSquare
import Formal.SHIGURE.Part5.Transport.MixedScalar
import Formal.SHIGURE.Part5.Transport.MixedScalarTriple
import Formal.SHIGURE.Part5.Transport.MixedSign
import Formal.SHIGURE.Part5.Transport.MixedSquare
import Formal.SHIGURE.Part5.Transport.MixedTensor
import Formal.SHIGURE.Part5.Transport.MixedTriple
import Formal.SHIGURE.Part5.Transport.MixedUnit
import Formal.SHIGURE.Part5.Transport.MixedUnitSquare
import Formal.SHIGURE.Part5.Transport.MixedValues
import Formal.SHIGURE.Part5.Transport.MixedWhisker

/-! # 第14章 §14.3　解釈と係数の混合比較の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5MixedAdjunction

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Multilinear.Mixed.pull_map,
  SHIGURE.Transport.Multilinear.Mixed.nested,
  SHIGURE.Transport.Multilinear.Mixed.composite_eq,
  SHIGURE.Transport.Multilinear.Mixed.composite_apply,
  SHIGURE.Transport.Multilinear.Mixed.identity_eq,
  SHIGURE.Transport.Multilinear.Mixed.identity_apply,
  SHIGURE.Transport.Multilinear.Mixed.Base,
  SHIGURE.Transport.Multilinear.Mixed.Base.Fiber,
  SHIGURE.Transport.Multilinear.Mixed.Base.arrow,
  SHIGURE.Transport.Multilinear.Mixed.Base.arrow_comp,
  SHIGURE.Transport.Multilinear.Mixed.Base.representative,
  SHIGURE.Transport.Multilinear.Mixed.Base.arrow_representative,
  SHIGURE.Transport.Multilinear.Mixed.Base.pull,
  SHIGURE.Transport.Multilinear.Mixed.Base.pull_arrow,
  SHIGURE.Transport.Multilinear.Mixed.Base.pull_id,
  SHIGURE.Transport.Multilinear.Mixed.Base.pull_comp,
  SHIGURE.Transport.Multilinear.Mixed.Base.push,
  SHIGURE.Transport.Multilinear.Mixed.Base.adj,
  SHIGURE.Transport.Multilinear.Mixed.canonical,
  SHIGURE.Transport.Multilinear.Mixed.canonical_unit,
  SHIGURE.Transport.Multilinear.Mixed.canonical_ext,
  SHIGURE.Transport.Multilinear.Mixed.canonical_trans,
  SHIGURE.Transport.Multilinear.Mixed.canonical_refl,
  SHIGURE.Transport.Multilinear.Mixed.canonical_symm,
  SHIGURE.Transport.Multilinear.Mixed.delta_tower,
  SHIGURE.Transport.Multilinear.Mixed.delta_id,
  SHIGURE.Transport.Multilinear.Mixed.Base.comp,
  SHIGURE.Transport.Multilinear.Mixed.Base.comp_eq_canonical,
  SHIGURE.Transport.Multilinear.Mixed.Base.ident,
  SHIGURE.Transport.Multilinear.Mixed.Base.assoc,
  SHIGURE.Transport.Multilinear.Mixed.Base.id_comp,
  SHIGURE.Transport.Multilinear.Mixed.Base.comp_id,
  SHIGURE.Transport.Multilinear.Mixed.composite,
  SHIGURE.Transport.Multilinear.Mixed.identity,
  SHIGURE.Transport.Multilinear.Mixed.delta,
  SHIGURE.Transport.Multilinear.Mixed.left,
  SHIGURE.Transport.Multilinear.Mixed.right,
  SHIGURE.Transport.Multilinear.Mixed.mixed,
  SHIGURE.Transport.Multilinear.Mixed.right_comp,
  SHIGURE.Transport.Multilinear.Mixed.compose,
  SHIGURE.Transport.Multilinear.Mixed.mixed_eq,
  SHIGURE.Transport.Multilinear.Mixed.compose_eq_canonical,
  SHIGURE.Transport.Multilinear.Mixed.chart,
  SHIGURE.Transport.Multilinear.Mixed.moved,
  SHIGURE.Transport.Multilinear.Mixed.coordinates,
  SHIGURE.Transport.Multilinear.Mixed.coordinateSquare,
  SHIGURE.Transport.Multilinear.Mixed.coordinateSquare_eq,
  SHIGURE.Transport.Multilinear.Mixed.coordinate_app,
  SHIGURE.Transport.Multilinear.Mixed.coordinate_tmul,
  SHIGURE.Transport.Multilinear.Mixed.mixed_apply,
  SHIGURE.Transport.Multilinear.Mixed.scalar_first,
  SHIGURE.Transport.Multilinear.Mixed.delta_eq,
  SHIGURE.Transport.Multilinear.Mixed.delta_one,
  SHIGURE.Transport.Multilinear.Mixed.Example.same,
  SHIGURE.Transport.Multilinear.Mixed.Example.source,
  SHIGURE.Transport.Multilinear.Mixed.Example.injective,
  SHIGURE.Transport.Multilinear.Mixed.Example.unit_one,
  SHIGURE.Transport.Multilinear.Mixed.Example.nonzero,
  SHIGURE.Transport.Multilinear.Mixed.Example.distinguish,
  SHIGURE.Transport.Multilinear.Mixed.canonical_horizontal,
  SHIGURE.Transport.Multilinear.Mixed.canonical_assoc,
  SHIGURE.Transport.Multilinear.Mixed.canonical_left,
  SHIGURE.Transport.Multilinear.Mixed.canonical_right,
  SHIGURE.Transport.Multilinear.Mixed.delta_composite,
  SHIGURE.Transport.Multilinear.Mixed.delta_identity,
  SHIGURE.Transport.Multilinear.Mixed.coordinate_delta,
  SHIGURE.Transport.Multilinear.Mixed.names_cancel,
  SHIGURE.Transport.Multilinear.Mixed.names_iso,
  SHIGURE.Transport.Multilinear.Mixed.names_delta,
  SHIGURE.Transport.Multilinear.Mixed.operation_apply,
  SHIGURE.Transport.Multilinear.Mixed.rename_restrict,
  SHIGURE.Transport.Multilinear.Mixed.operation_restrict,
  SHIGURE.Transport.Multilinear.Mixed.compose_eq,
  SHIGURE.Transport.Multilinear.Mixed.Base.represented,
  SHIGURE.Transport.Multilinear.Mixed.Base.represented_comp,
  SHIGURE.Transport.Multilinear.Mixed.Base.squareIso,
  SHIGURE.Transport.Multilinear.Mixed.Base.squareIso_eq,
  SHIGURE.Transport.Multilinear.Mixed.inverseAdjunction,
  SHIGURE.Transport.Multilinear.Mixed.cancel,
  SHIGURE.Transport.Multilinear.Mixed.renameAdj,
  SHIGURE.Transport.Multilinear.Mixed.reindex,
  SHIGURE.Transport.Multilinear.Mixed.reindex_eq_canonical,
  SHIGURE.Transport.Multilinear.Mixed.unit_target_eq,
  SHIGURE.Transport.Multilinear.Mixed.pull_unit,
  SHIGURE.Transport.Multilinear.Mixed.rename_square,
  SHIGURE.Transport.Multilinear.Mixed.reindex_delta,
  SHIGURE.Transport.Multilinear.Mixed.scalar_comp,
  SHIGURE.Transport.Multilinear.Mixed.scalar_id,
  SHIGURE.Transport.Multilinear.Mixed.scalar_assoc,
  SHIGURE.Transport.Multilinear.Mixed.scalar_start,
  SHIGURE.Transport.Multilinear.Mixed.scalar_finish,
  SHIGURE.Transport.Multilinear.Mixed.Example.signSquare,
  SHIGURE.Transport.Multilinear.Mixed.Example.sign_apply,
  SHIGURE.Transport.Multilinear.Mixed.Example.sign_changes,
  SHIGURE.Transport.Multilinear.Mixed.restriction_comp,
  SHIGURE.Transport.Multilinear.Mixed.restriction_id,
  SHIGURE.Transport.Multilinear.Mixed.across,
  SHIGURE.Transport.Multilinear.Mixed.same_model,
  SHIGURE.Transport.Multilinear.Mixed.square,
  SHIGURE.Transport.Multilinear.Mixed.exchange,
  SHIGURE.Transport.Multilinear.Mixed.exchange_eq,
  SHIGURE.Transport.Multilinear.Mixed.delta_apply,
  SHIGURE.Transport.Multilinear.Mixed.inv_apply,
  SHIGURE.Transport.Multilinear.Mixed.inv_sum,
  SHIGURE.Transport.Multilinear.Mixed.reassociate,
  SHIGURE.Transport.Multilinear.Mixed.triple,
  SHIGURE.Transport.Multilinear.Mixed.start,
  SHIGURE.Transport.Multilinear.Mixed.finish,
  SHIGURE.Transport.Multilinear.Mixed.transport,
  SHIGURE.Transport.Multilinear.Mixed.canonical_apply,
  SHIGURE.Transport.Multilinear.Mixed.canonical_comp_apply,
  SHIGURE.Transport.Multilinear.Mixed.inverse_unit,
  SHIGURE.Transport.Multilinear.Mixed.inverse_square,
  SHIGURE.Transport.Multilinear.Mixed.exchange_apply,
  SHIGURE.Transport.Multilinear.Mixed.mixed_unit,
  SHIGURE.Transport.Multilinear.Mixed.left_obj,
  SHIGURE.Transport.Multilinear.Mixed.left_map,
  SHIGURE.Transport.Multilinear.Mixed.right_obj,
  SHIGURE.Transport.Multilinear.Mixed.right_map,
  SHIGURE.Transport.Multilinear.Mixed.composite_inv,
  SHIGURE.Transport.Multilinear.Mixed.before,
  SHIGURE.Transport.Multilinear.Mixed.after,
  SHIGURE.Transport.Multilinear.Mixed.canonical_congr
]

end SHIGURE.AxiomAudit.Part5MixedAdjunction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5MixedAdjunction
