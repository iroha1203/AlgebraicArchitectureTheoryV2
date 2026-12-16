import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsCategory
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsExample
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsFunctor
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsMaps
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsModules
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsRecovery
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsRestriction

/-! # Kernel audit for coefficient descent in Definition 10.2 -/

namespace SHIGURE.AxiomAudit.Part4CoeffPairs

/-- The Definition 10.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.CoeffPairs.Data,
  SHIGURE.CoeffPairs.extend,
  SHIGURE.CoeffPairs.ofSquares,
  SHIGURE.CoeffPairs.ofSquares_app,
  SHIGURE.CoeffPairs.recover,
  SHIGURE.CoeffPairs.restore,
  SHIGURE.CoeffPairs.equivalence,
  SHIGURE.CoeffPairs.comparisonIsEquivalence,
  SHIGURE.CoeffPairs.Example.charts,
  SHIGURE.CoeffPairs.Example.zeroEnd,
  SHIGURE.CoeffPairs.Example.distinct,
  SHIGURE.CoeffPairs.Example.contrast,
  SHIGURE.CoeffPairs.restrictMap,
  SHIGURE.CoeffPairs.restrictMap_app,
  SHIGURE.CoeffPairs.hom_ext,
  SHIGURE.CoeffPairs.evaluate,
  SHIGURE.CoeffPairs.comparison,
  SHIGURE.CoeffPairs.squares,
  SHIGURE.CoeffPairs.theta_comm,
  SHIGURE.CoeffPairs.ofSquares_squares,
  SHIGURE.CoeffPairs.isIso_iff,
  SHIGURE.CoeffPairs.inv_app,
  SHIGURE.CoeffPairs.fppfModules_isEquivalence,
  SHIGURE.CoeffPairs.zariskiModules_isEquivalence,
  SHIGURE.CoeffPairs.fppfModules_glue,
  SHIGURE.CoeffPairs.zariskiModules_glue,
  SHIGURE.CoeffPairs.homEquiv,
  SHIGURE.CoeffPairs.homEquiv_app,
  SHIGURE.CoeffPairs.preimage_app,
  SHIGURE.CoeffPairs.preimage_isIso,
  SHIGURE.CoeffPairs.inverse_app,
  SHIGURE.CoeffPairs.comparison_on,
  SHIGURE.CoeffPairs.restrict,
  SHIGURE.CoeffPairs.restrict_overlap,
  SHIGURE.CoeffPairs.restrict_obj,
  SHIGURE.CoeffPairs.restrict_hom
]

end SHIGURE.AxiomAudit.Part4CoeffPairs

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CoeffPairs
