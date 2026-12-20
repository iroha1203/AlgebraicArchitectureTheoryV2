import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Geometry.BettiCompute
import Formal.SHIGURE.Part5.Geometry.BettiDerived
import Formal.SHIGURE.Part5.Geometry.BettiExact
import Formal.SHIGURE.Part5.Geometry.BettiFiber
import Formal.SHIGURE.Part5.Geometry.BettiFree
import Formal.SHIGURE.Part5.Geometry.BettiLocal
import Formal.SHIGURE.Part5.Geometry.BettiLocalTest
import Formal.SHIGURE.Part5.Geometry.BettiMatrix
import Formal.SHIGURE.Part5.Geometry.BettiProjective
import Formal.SHIGURE.Part5.Geometry.BettiResidue
import Formal.SHIGURE.Part5.Geometry.BettiRestrict
import Formal.SHIGURE.Part5.Geometry.BettiStalk
import Formal.SHIGURE.Part5.Geometry.BettiStalkTest
import Formal.SHIGURE.Part5.Geometry.BettiTransport
import Formal.SHIGURE.Part5.Geometry.BettiUpper
import Formal.SHIGURE.Part5.Geometry.BettiRankOneTest

/-! # 補題D.4 の導来ファイバーと一次 Betti 数の上半連続性の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5DerivedBetti

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Betti.finrank_localModel,
  SHIGURE.Diagnostic.Betti.betti_onOpen,
  SHIGURE.Diagnostic.Betti.stalkComplex,
  SHIGURE.Diagnostic.Betti.stalkDerivedIso,
  SHIGURE.Diagnostic.Betti.moduleStalk_preservesFiniteLimits,
  SHIGURE.Diagnostic.Betti.moduleStalk_preservesFiniteColimits,
  SHIGURE.Diagnostic.Betti.moduleStalk_preservesHomology,
  SHIGURE.Diagnostic.Betti.exists_projective,
  SHIGURE.Diagnostic.Betti.representative,
  SHIGURE.Diagnostic.Betti.representative_isKProjective,
  SHIGURE.Diagnostic.Betti.representativeIso,
  SHIGURE.Diagnostic.Betti.derivedFiber,
  SHIGURE.Diagnostic.Betti.betti,
  SHIGURE.Diagnostic.Betti.fiberComparison,
  SHIGURE.Diagnostic.Betti.betti_eq,
  SHIGURE.Diagnostic.Betti.freeStalkEquiv,
  SHIGURE.Diagnostic.Betti.freeStalkEquiv_germ,
  SHIGURE.Diagnostic.Betti.restrict_additive,
  SHIGURE.Diagnostic.Betti.onOpen,
  SHIGURE.Diagnostic.Betti.standard,
  SHIGURE.Diagnostic.Betti.PseudoCoherent,
  SHIGURE.Diagnostic.Betti.Perfect,
  SHIGURE.Diagnostic.Betti.Perfect.pseudoCoherent,
  SHIGURE.Diagnostic.Betti.emptyComplex,
  SHIGURE.Diagnostic.Betti.perfect_emptyComplex,
  SHIGURE.Diagnostic.Betti.pseudoCoherent_emptyComplex,
  SHIGURE.Diagnostic.Betti.unbounded,
  SHIGURE.Diagnostic.Betti.not_pseudoCoherent_unbounded,
  SHIGURE.Diagnostic.Betti.not_perfect_unbounded,
  SHIGURE.Diagnostic.Betti.sectionBasis,
  SHIGURE.Diagnostic.Betti.stalkBasis,
  SHIGURE.Diagnostic.Betti.stalkBasis_repr_germ,
  SHIGURE.Diagnostic.Betti.stalkBasis_apply,
  SHIGURE.Diagnostic.Betti.sectionMatrix,
  SHIGURE.Diagnostic.Betti.stalkBasis_matrix,
  SHIGURE.Diagnostic.Betti.localModel,
  SHIGURE.Diagnostic.Betti.isKProjective_localModel,
  SHIGURE.Diagnostic.Betti.value_residue,
  SHIGURE.Diagnostic.Betti.restrictStalkIso,
  SHIGURE.Diagnostic.Betti.restrictStalkIso_hom_app_germ,
  SHIGURE.Diagnostic.Betti.atStalk,
  SHIGURE.Diagnostic.Betti.germ_smul,
  SHIGURE.Diagnostic.Betti.atStalkMap,
  SHIGURE.Diagnostic.Betti.moduleStalk,
  SHIGURE.Diagnostic.Betti.moduleStalk_map_germ,
  SHIGURE.Diagnostic.Betti.moduleStalk_additive,
  SHIGURE.Diagnostic.Betti.unit_test,
  SHIGURE.Diagnostic.Betti.transportBasis,
  SHIGURE.Diagnostic.Betti.transportBasis_apply,
  SHIGURE.Diagnostic.Betti.transportBasis_matrix,
  SHIGURE.Diagnostic.Betti.finite_derivedFiber,
  SHIGURE.Diagnostic.Betti.upperSemicontinuous_betti,
  SHIGURE.Diagnostic.Betti.lineComplex,
  SHIGURE.Diagnostic.Betti.perfect_lineComplex,
  SHIGURE.Diagnostic.Betti.line_test
]

end SHIGURE.AxiomAudit.Part5DerivedBetti

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5DerivedBetti
