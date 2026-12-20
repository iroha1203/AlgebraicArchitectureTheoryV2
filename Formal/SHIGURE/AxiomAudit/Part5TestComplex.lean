import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Spectral.TestAbove
import Formal.SHIGURE.Part5.Spectral.TestChain
import Formal.SHIGURE.Part5.Spectral.TestCompare
import Formal.SHIGURE.Part5.Spectral.TestComplexId
import Formal.SHIGURE.Part5.Spectral.TestEval
import Formal.SHIGURE.Part5.Spectral.TestEvalComplex
import Formal.SHIGURE.Part5.Spectral.TestFace
import Formal.SHIGURE.Part5.Spectral.TestGlobal
import Formal.SHIGURE.Part5.Spectral.TestGlobalCompare
import Formal.SHIGURE.Part5.Spectral.TestIdentity
import Formal.SHIGURE.Part5.Spectral.TestRoots
import Formal.SHIGURE.Part5.Spectral.TestSections
import Formal.SHIGURE.Part5.Spectral.TestSystem
import Formal.SHIGURE.Part5.Spectral.TestZero

/-! # 定理D.8 の試験 site 上の層複体と標準比較の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5TestComplex

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Tests.aboveIso,
  SHIGURE.Diagnostic.Tests.aboveIso_fst,
  SHIGURE.Diagnostic.Tests.aboveIso_snd,
  SHIGURE.Diagnostic.Tests.aboveIso_inv_fst,
  SHIGURE.Diagnostic.Tests.aboveIso_inv_snd,
  SHIGURE.Diagnostic.CellSheaf.termIso_naturality,
  SHIGURE.Diagnostic.CellSheaf.complexIso_naturality,
  SHIGURE.Diagnostic.CellSheaf.complexIso_comp_natTrans,
  SHIGURE.Diagnostic.Tests.systemIso_compare,
  SHIGURE.Diagnostic.Tests.complexIso_compare,
  SHIGURE.Diagnostic.Tests.changeArrow,
  SHIGURE.Diagnostic.Tests.changeArrow_base,
  SHIGURE.Diagnostic.Tests.changeArrow_arrow,
  SHIGURE.Diagnostic.Tests.aboveIso_inv_changeArrow,
  SHIGURE.Diagnostic.Tests.changeArrow_naturality,
  SHIGURE.Diagnostic.Tests.changeArrow_id,
  SHIGURE.Diagnostic.Tests.changeArrow_comp,
  SHIGURE.Diagnostic.CellSheaf.termIso_id,
  SHIGURE.Diagnostic.CellSheaf.complexIso_id,
  SHIGURE.Diagnostic.RootFamily.changeSystemIso_id,
  SHIGURE.Diagnostic.RootFamily.changeComplexIso_id,
  SHIGURE.Diagnostic.Tests.aboveIso_inv_naturality,
  SHIGURE.Diagnostic.Tests.evalIso,
  SHIGURE.Diagnostic.Tests.evalIso_hom_app,
  SHIGURE.Diagnostic.Tests.evalIso_inv_app,
  SHIGURE.Diagnostic.Tests.globalIso_face,
  SHIGURE.Diagnostic.Tests.systemIso,
  SHIGURE.Diagnostic.Tests.systemIso_hom_app,
  SHIGURE.Diagnostic.Tests.complexIso,
  SHIGURE.Diagnostic.Tests.complexIso_zero,
  SHIGURE.Diagnostic.Tests.complexIso_one,
  SHIGURE.Diagnostic.Tests.complexIso_two,
  SHIGURE.Diagnostic.Tests.embed_move,
  SHIGURE.Diagnostic.Tests.face,
  SHIGURE.Diagnostic.Tests.face_app,
  SHIGURE.Diagnostic.Tests.face_id,
  SHIGURE.Diagnostic.Tests.face_comp,
  SHIGURE.Diagnostic.Tests.aboveIso_inv_embed,
  SHIGURE.Diagnostic.Tests.global,
  SHIGURE.Diagnostic.Tests.globalIso,
  SHIGURE.Diagnostic.Tests.globalIso_val,
  SHIGURE.Diagnostic.Tests.evaluationChangeAdj,
  SHIGURE.Diagnostic.Tests.evaluationChangeAdj_app,
  SHIGURE.Diagnostic.Tests.evaluationChange,
  SHIGURE.Diagnostic.Tests.homEquiv_evaluationChange,
  SHIGURE.Diagnostic.Tests.globalIso_compareAdj,
  SHIGURE.Diagnostic.Tests.globalIso_compare,
  SHIGURE.SmallEtale.leftId,
  SHIGURE.SmallEtale.leftId_eq,
  SHIGURE.SmallEtale.changeId,
  SHIGURE.SmallEtale.forwardId,
  SHIGURE.SmallEtale.backwardId,
  SHIGURE.SmallEtale.compareAbove_id,
  SHIGURE.SmallEtale.compareAdj_id,
  SHIGURE.SmallEtale.compare_id,
  SHIGURE.Diagnostic.Tests.move,
  SHIGURE.Diagnostic.Tests.move_id,
  SHIGURE.Diagnostic.Tests.move_comp,
  SHIGURE.Diagnostic.Tests.roots,
  SHIGURE.Diagnostic.Tests.display,
  SHIGURE.Diagnostic.Tests.roots_isPullback,
  SHIGURE.Diagnostic.Tests.sections,
  SHIGURE.Diagnostic.Tests.sections_map,
  SHIGURE.Diagnostic.Tests.system,
  SHIGURE.Diagnostic.Tests.finiteBiproducts,
  SHIGURE.Diagnostic.Tests.complex,
  SHIGURE.Diagnostic.Tests.zeroSection,
  SHIGURE.Diagnostic.Tests.zeroSection_display,
  SHIGURE.Diagnostic.Tests.roots_test
]

end SHIGURE.AxiomAudit.Part5TestComplex

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5TestComplex
