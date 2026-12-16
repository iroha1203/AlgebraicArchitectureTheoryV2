import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverComparison
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverData
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverEffective
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverFull
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverInverse
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverSquare
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverTransition

/-! # Kernel audit for Zariski descent of primitive sheaf structures in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4SheafCover

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SheafCover.canonical,
  SHIGURE.SheafCover.canonical_apply,
  SHIGURE.SheafCover.onMaps,
  SHIGURE.SheafCover.comparison,
  SHIGURE.SheafCover.Fiber,
  SHIGURE.SheafCover.Data,
  SHIGURE.SheafCover.Hom,
  SHIGURE.SheafCover.hom_ext,
  SHIGURE.SheafCover.category,
  SHIGURE.SheafCover.project,
  SHIGURE.SheafCover.carrierArrow,
  SHIGURE.SheafCover.effective,
  SHIGURE.SheafCover.effective_hom_app,
  SHIGURE.SheafCover.comparisonIsEquivalence,
  SHIGURE.SheafCover.globalMap,
  SHIGURE.SheafCover.globalMap_square,
  SHIGURE.SheafCover.globalMap_app,
  SHIGURE.SheafCover.globalMap_isIso_iff,
  SHIGURE.SheafCover.inverse_app,
  SHIGURE.SheafCover.Example.names,
  SHIGURE.SheafCover.Example.labels,
  SHIGURE.SheafCover.Example.forgetLabel,
  SHIGURE.SheafCover.Example.cover,
  SHIGURE.SheafCover.Example.charts,
  SHIGURE.SheafCover.Example.datum,
  SHIGURE.SheafCover.Example.collapse,
  SHIGURE.SheafCover.Example.gluedCollapse,
  SHIGURE.SheafCover.Example.contrast,
  SHIGURE.SheafCover.Example.recovered,
  SHIGURE.SheafCover.existsUnique_preimage,
  SHIGURE.SheafCover.comparisonFull,
  SHIGURE.SheafCover.comparisonFaithful,
  SHIGURE.SheafCover.isIso_iff,
  SHIGURE.SheafCover.ofTests,
  SHIGURE.SheafCover.chart_eq,
  SHIGURE.SheafCover.charts,
  SHIGURE.SheafCover.charts_apply
]

end SHIGURE.AxiomAudit.Part4SheafCover

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SheafCover
