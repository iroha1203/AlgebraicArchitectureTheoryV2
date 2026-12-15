import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.CountableTower
import Formal.SHIGURE.Part4.HomologicalFoundations.MittagLeffler
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerComparison
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerEmbedding
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerFiniteSum
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerImages
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerProtocol

/-! # Kernel audit for Appendix C.4 and the protocol shift equation -/

namespace SHIGURE.AxiomAudit.Part4CountableTowers

/-- The C.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.CountableTower.shiftDifference,
  SHIGURE.CountableTower.shiftDifference_apply,
  SHIGURE.CountableTower.Limit,
  SHIGURE.CountableTower.LimOne,
  SHIGURE.CountableTower.mem_limit_iff,
  SHIGURE.CountableTower.class_eq_zero_iff,
  SHIGURE.CountableTower.limOne_vanishes_iff,
  SHIGURE.CountableTower.shift_surjective,
  SHIGURE.CountableTower.transition,
  SHIGURE.CountableTower.transition_self,
  SHIGURE.CountableTower.transition_succ,
  SHIGURE.CountableTower.transition_comp,
  SHIGURE.CountableTower.MittagLeffler,
  SHIGURE.CountableTower.exists_approximation,
  SHIGURE.CountableTower.shift_surjective_of_mittagLeffler,
  SHIGURE.CountableTower.limOne_subsingleton,
  SHIGURE.CountableTower.mittagLeffler_of_surjective,
  SHIGURE.CountableTower.towerFunctor,
  SHIGURE.CountableTower.mittagLeffler_iff_isMittagLeffler,
  SHIGURE.CountableTower.transition_limit_apply,
  SHIGURE.CountableTower.limitEquivSections,
  SHIGURE.CountableTower.InitialProduct,
  SHIGURE.CountableTower.initialProjection,
  SHIGURE.CountableTower.initialProjection_apply,
  SHIGURE.CountableTower.initialProjection_surjective,
  SHIGURE.CountableTower.initialProjection_limOne_subsingleton,
  SHIGURE.CountableTower.initialEmbedding,
  SHIGURE.CountableTower.initialEmbedding_apply,
  SHIGURE.CountableTower.initialEmbedding_last,
  SHIGURE.CountableTower.initialEmbedding_injective,
  SHIGURE.CountableTower.initialEmbedding_natural,
  SHIGURE.CountableTower.partialSolution,
  SHIGURE.CountableTower.partialSolution_succ,
  SHIGURE.CountableTower.partialSolution_split,
  SHIGURE.CountableTower.shift_surjective_of_eventually_zero,
  SHIGURE.CountableTower.stableImage,
  SHIGURE.CountableTower.mem_stableImage_iff,
  SHIGURE.CountableTower.stableImage_eq_range,
  SHIGURE.CountableTower.map_stableImage,
  SHIGURE.CountableTower.imageStep,
  SHIGURE.CountableTower.imageStep_val,
  SHIGURE.CountableTower.imageStep_surjective,
  SHIGURE.CountableTower.quotientStep,
  SHIGURE.CountableTower.quotient_transition,
  SHIGURE.CountableTower.quotient_eventually_zero,
  SHIGURE.CountableTower.doubling,
  SHIGURE.CountableTower.doubling_apply,
  SHIGURE.CountableTower.protocol_nonempty_iff,
  SHIGURE.CountableTower.zero_class,
  SHIGURE.CountableTower.alternating,
  SHIGURE.CountableTower.alternating_class_ne_zero,
  SHIGURE.CountableTower.no_alternating_arrow,
  SHIGURE.CountableTower.identity_mittagLeffler,
  SHIGURE.CountableTower.doubling_not_mittagLeffler
]

end SHIGURE.AxiomAudit.Part4CountableTowers

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CountableTowers
