import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.SetAdjunction
import Formal.SHIGURE.Part5.Transport.SetCongruence
import Formal.SHIGURE.Part5.Transport.SetEvaluation
import Formal.SHIGURE.Part5.Transport.SetExistence
import Formal.SHIGURE.Part5.Transport.SetFactor
import Formal.SHIGURE.Part5.Transport.SetFree
import Formal.SHIGURE.Part5.Transport.SetInclusion
import Formal.SHIGURE.Part5.Transport.SetLift
import Formal.SHIGURE.Part5.Transport.SetNoAdjoint
import Formal.SHIGURE.Part5.Transport.SetOperationTest
import Formal.SHIGURE.Part5.Transport.SetPair
import Formal.SHIGURE.Part5.Transport.SetQuotient
import Formal.SHIGURE.Part5.Transport.SetRelationTest
import Formal.SHIGURE.Part5.Transport.SetRelations
import Formal.SHIGURE.Part5.Transport.SetTerms
import Formal.SHIGURE.Part5.Transport.SetUnit

/-! # 第14章 §14.3　項の合同関係と非空集合の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5SetAdjunction

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Equational.hom_ext,
  SHIGURE.Transport.Equational.hom,
  SHIGURE.Transport.Equational.post,
  SHIGURE.Transport.Equational.left,
  SHIGURE.Transport.Equational.adjunction,
  SHIGURE.Transport.Equational.has_left,
  SHIGURE.Transport.Equational.Pairs,
  SHIGURE.Transport.Equational.Compatible,
  SHIGURE.Transport.Equational.generated,
  SHIGURE.Transport.Equational.contains,
  SHIGURE.Transport.Equational.compatible,
  SHIGURE.Transport.Equational.least,
  SHIGURE.Transport.Equational.evaluate,
  SHIGURE.Transport.Equational.evaluate_generator,
  SHIGURE.Transport.Equational.free_ext,
  SHIGURE.Transport.Equational.Existence.signature,
  SHIGURE.Transport.Equational.Existence.sets,
  SHIGURE.Transport.Equational.Existence.inhabited,
  SHIGURE.Transport.Equational.Existence.ofType,
  SHIGURE.Transport.Equational.Existence.holds_iff,
  SHIGURE.Transport.Equational.Existence.empty_fails,
  SHIGURE.Transport.Equational.Existence.two,
  SHIGURE.Transport.Equational.Existence.diagonal,
  SHIGURE.Transport.Equational.Existence.accepted,
  SHIGURE.Transport.Equational.Existence.rejected,
  SHIGURE.Transport.Equational.kernel,
  SHIGURE.Transport.Equational.descend,
  SHIGURE.Transport.Equational.descend_apply,
  SHIGURE.Transport.Equational.factor,
  SHIGURE.Transport.Equational.project_factor,
  SHIGURE.Transport.Equational.project_ext,
  SHIGURE.Transport.Equational.Equations,
  SHIGURE.Transport.Equational.Word,
  SHIGURE.Transport.Equational.free,
  SHIGURE.Transport.Equational.generator,
  SHIGURE.Transport.Equational.Existence.carrier,
  SHIGURE.Transport.Equational.Existence.carrier_obj,
  SHIGURE.Transport.Equational.Existence.carrier_map,
  SHIGURE.Transport.Equational.Existence.carrier_equivalence,
  SHIGURE.Transport.Equational.Existence.nonemptySets,
  SHIGURE.Transport.Equational.Existence.nonempty_test,
  SHIGURE.Transport.Equational.Existence.underlying,
  SHIGURE.Transport.Equational.Existence.underlying_obj,
  SHIGURE.Transport.Equational.Existence.underlying_map,
  SHIGURE.Transport.Equational.Existence.underlying_equivalence,
  SHIGURE.Transport.Equational.Existence.square,
  SHIGURE.Transport.Equational.Existence.inclusion_not_isRightAdjoint,
  SHIGURE.Transport.Equational.unit,
  SHIGURE.Transport.Equational.values,
  SHIGURE.Transport.Equational.extend,
  SHIGURE.Transport.Equational.extend_gen,
  SHIGURE.Transport.Equational.respects,
  SHIGURE.Transport.Equational.lift,
  SHIGURE.Transport.Equational.lift_image,
  SHIGURE.Transport.Equational.Existence.mapOfFunction,
  SHIGURE.Transport.Equational.Existence.mapOfFunction_apply,
  SHIGURE.Transport.Equational.Existence.isInitialEmpty,
  SHIGURE.Transport.Equational.Existence.constant,
  SHIGURE.Transport.Equational.Existence.constant_ne,
  SHIGURE.Transport.Equational.Existence.not_isInitial,
  SHIGURE.Transport.Equational.Existence.forget_not_isRightAdjoint,
  SHIGURE.Transport.Equational.Pair.translation,
  SHIGURE.Transport.Equational.Pair.node,
  SHIGURE.Transport.Equational.Pair.distinct,
  SHIGURE.Transport.Equational.Pair.equal,
  SHIGURE.Transport.Equational.Pair.signature,
  SHIGURE.Transport.Equational.Pair.bits,
  SHIGURE.Transport.Equational.Pair.inputs,
  SHIGURE.Transport.Equational.Pair.arg,
  SHIGURE.Transport.Equational.Pair.fails,
  SHIGURE.Transport.Equational.Pair.seed,
  SHIGURE.Transport.Equational.Pair.seed_test,
  SHIGURE.Transport.Equational.Pair.succeeds,
  SHIGURE.Transport.Equational.Pair.forces,
  SHIGURE.Transport.Equational.quotient,
  SHIGURE.Transport.Equational.project,
  SHIGURE.Transport.Equational.project_apply,
  SHIGURE.Transport.Equational.project_surjective,
  SHIGURE.Transport.Equational.assignment_surjective,
  SHIGURE.Transport.Equational.Existence.keep,
  SHIGURE.Transport.Equational.Existence.target,
  SHIGURE.Transport.Equational.Existence.accepts,
  SHIGURE.Transport.Equational.Existence.separated,
  SHIGURE.Transport.Equational.Existence.rejects,
  SHIGURE.Transport.Equational.Existence.thin,
  SHIGURE.Transport.Equational.Existence.identify,
  SHIGURE.Transport.Equational.Existence.merged,
  SHIGURE.Transport.Equational.leaves,
  SHIGURE.Transport.Equational.raw,
  SHIGURE.Transport.Equational.gen,
  SHIGURE.Transport.Equational.Relation,
  SHIGURE.Transport.Equational.closed,
  SHIGURE.Transport.Equational.identifies,
  SHIGURE.Transport.Equational.satisfies,
  SHIGURE.Transport.Equational.model,
  SHIGURE.Transport.Equational.image,
  SHIGURE.Transport.Equational.totalValue_map,
  SHIGURE.Transport.Equational.translated,
  SHIGURE.Transport.Equational.translated_map,
  SHIGURE.Transport.Equational.translated_total,
  SHIGURE.Transport.Equational.translated_quantity,
  SHIGURE.Transport.Equational.left_obj,
  SHIGURE.Transport.Equational.left_map,
  SHIGURE.Transport.Equational.unit_apply,
  SHIGURE.Transport.Equational.counit_apply,
  SHIGURE.Transport.Equational.pre,
  SHIGURE.Transport.Equational.triangles
]

end SHIGURE.AxiomAudit.Part5SetAdjunction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5SetAdjunction
