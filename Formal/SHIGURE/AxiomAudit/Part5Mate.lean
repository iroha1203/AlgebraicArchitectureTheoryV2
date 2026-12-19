import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.Mate
import Formal.SHIGURE.Part5.Transport.MateBase
import Formal.SHIGURE.Part5.Transport.MateBaseId
import Formal.SHIGURE.Part5.Transport.MateBaseVId
import Formal.SHIGURE.Part5.Transport.MateCanonical
import Formal.SHIGURE.Part5.Transport.MateChange
import Formal.SHIGURE.Part5.Transport.MateCompare
import Formal.SHIGURE.Part5.Transport.MateComplete
import Formal.SHIGURE.Part5.Transport.MateConjugate
import Formal.SHIGURE.Part5.Transport.MateDelta
import Formal.SHIGURE.Part5.Transport.MateFormula
import Formal.SHIGURE.Part5.Transport.MateFull
import Formal.SHIGURE.Part5.Transport.MateFullChange
import Formal.SHIGURE.Part5.Transport.MateFullId
import Formal.SHIGURE.Part5.Transport.MateFullPaste
import Formal.SHIGURE.Part5.Transport.MateFullPasting
import Formal.SHIGURE.Part5.Transport.MateFullUnit
import Formal.SHIGURE.Part5.Transport.MateGenerator
import Formal.SHIGURE.Part5.Transport.MateIdentity
import Formal.SHIGURE.Part5.Transport.MateIso
import Formal.SHIGURE.Part5.Transport.MateMixed
import Formal.SHIGURE.Part5.Transport.MateMixedPaste
import Formal.SHIGURE.Part5.Transport.MateMixedUnit
import Formal.SHIGURE.Part5.Transport.MateOrder
import Formal.SHIGURE.Part5.Transport.MatePaste
import Formal.SHIGURE.Part5.Transport.MatePure
import Formal.SHIGURE.Part5.Transport.MateRational
import Formal.SHIGURE.Part5.Transport.MateRepresent

/-! # 第15章 §15.1　随伴から生成される正方形の比較の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Mate

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Beck.direct,
  SHIGURE.Transport.Beck.via,
  SHIGURE.Transport.Beck.correspondence,
  SHIGURE.Transport.Beck.generated,
  SHIGURE.Transport.Beck.naturality,
  SHIGURE.Transport.Beck.unique,
  SHIGURE.Transport.Beck.mixedIso_eq_canonical,
  SHIGURE.Transport.Beck.mixedIso_hComp,
  SHIGURE.Transport.Beck.mixedIso_vComp,
  SHIGURE.Transport.Beck.ident_eq_canonical,
  SHIGURE.Transport.Beck.mixedIso_hId,
  SHIGURE.Transport.Beck.mixedIso_vId,
  SHIGURE.Transport.Beck.canonical_hom,
  SHIGURE.Transport.Beck.canonical_square,
  SHIGURE.Transport.Beck.canonical_change,
  SHIGURE.Transport.Beck.counit_square,
  SHIGURE.Transport.Beck.transpose_square,
  SHIGURE.Transport.Beck.compare,
  SHIGURE.Transport.Beck.fullIso,
  SHIGURE.Transport.Beck.fullComparison,
  SHIGURE.Transport.Beck.fullComparison_hom,
  SHIGURE.Transport.Beck.rightIso,
  SHIGURE.Transport.Beck.counit_iso,
  SHIGURE.Transport.Beck.unit_iso,
  SHIGURE.Transport.Beck.replace,
  SHIGURE.Transport.Beck.deltaMap,
  SHIGURE.Transport.Beck.interpretIso,
  SHIGURE.Transport.Beck.delta_mixed,
  SHIGURE.Transport.Beck.correspondence_app,
  SHIGURE.Transport.Beck.reverse_app,
  SHIGURE.Transport.Beck.generated_app,
  SHIGURE.Transport.Beck.hom_formula,
  SHIGURE.Transport.Beck.fullIso_hom_app_val,
  SHIGURE.Transport.Beck.fullIso_compare,
  SHIGURE.Transport.Beck.full_change,
  SHIGURE.Transport.Beck.fullIso_hId,
  SHIGURE.Transport.Beck.fullIso_vId,
  SHIGURE.Transport.Beck.fullIso_hComp,
  SHIGURE.Transport.Beck.fullIso_vComp,
  SHIGURE.Transport.Beck.fullCell,
  SHIGURE.Transport.Beck.full_h_paste,
  SHIGURE.Transport.Beck.full_v_paste,
  SHIGURE.Transport.Beck.full_h_unit,
  SHIGURE.Transport.Beck.full_v_unit,
  SHIGURE.Transport.Beck.delta_generator,
  SHIGURE.Transport.Beck.h_identity,
  SHIGURE.Transport.Beck.v_identity,
  SHIGURE.Transport.Beck.h_unit,
  SHIGURE.Transport.Beck.v_unit,
  SHIGURE.Transport.Beck.generated_isIso,
  SHIGURE.Transport.Beck.iso,
  SHIGURE.Transport.Beck.iso_hom,
  SHIGURE.Transport.Beck.mixedIso,
  SHIGURE.Transport.Beck.mixedIso_eq,
  SHIGURE.Transport.Beck.mixedMap,
  SHIGURE.Transport.Beck.mixed_naturality,
  SHIGURE.Transport.Beck.mixedCell,
  SHIGURE.Transport.Beck.mixed_h_paste,
  SHIGURE.Transport.Beck.mixed_v_paste,
  SHIGURE.Transport.Beck.mixed_h_unit,
  SHIGURE.Transport.Beck.mixed_v_unit,
  SHIGURE.Transport.Beck.OrderExample.low,
  SHIGURE.Transport.Beck.OrderExample.high,
  SHIGURE.Transport.Beck.OrderExample.adj,
  SHIGURE.Transport.Beck.OrderExample.comparison,
  SHIGURE.Transport.Beck.OrderExample.upper,
  SHIGURE.Transport.Beck.OrderExample.lower,
  SHIGURE.Transport.Beck.horizontal,
  SHIGURE.Transport.Beck.h_paste,
  SHIGURE.Transport.Beck.v_paste,
  SHIGURE.Transport.Beck.corner,
  SHIGURE.Transport.Beck.scalar,
  SHIGURE.Transport.Beck.interpret,
  SHIGURE.Transport.Beck.commute,
  SHIGURE.Transport.Beck.scalar_pull,
  SHIGURE.Transport.Beck.interpret_pull,
  SHIGURE.Transport.Beck.Rational.value,
  SHIGURE.Transport.Beck.Rational.nonzero,
  SHIGURE.Transport.Beck.mixed_reverse,
  SHIGURE.Transport.Beck.mixed_change
]

end SHIGURE.AxiomAudit.Part5Mate

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Mate
