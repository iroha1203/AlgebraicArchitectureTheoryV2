import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.TreeAdjunction
import Formal.SHIGURE.Part5.Transport.TreeConstant
import Formal.SHIGURE.Part5.Transport.TreeEvaluation
import Formal.SHIGURE.Part5.Transport.TreeExample
import Formal.SHIGURE.Part5.Transport.TreeFactor
import Formal.SHIGURE.Part5.Transport.TreeFree
import Formal.SHIGURE.Part5.Transport.TreeIdeal
import Formal.SHIGURE.Part5.Transport.TreeKernel
import Formal.SHIGURE.Part5.Transport.TreeLawTest
import Formal.SHIGURE.Part5.Transport.TreeLift
import Formal.SHIGURE.Part5.Transport.TreeModel
import Formal.SHIGURE.Part5.Transport.TreeQuotient
import Formal.SHIGURE.Part5.Transport.TreeRelations
import Formal.SHIGURE.Part5.Transport.TreeSurjection
import Formal.SHIGURE.Part5.Transport.TreeUnit

/-! # 第14章 §14.3　型付き木と左随伴の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5TreeAdjunction

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Multilinear.Relative.hom_ext,
  SHIGURE.Transport.Multilinear.Relative.hom,
  SHIGURE.Transport.Multilinear.Relative.post,
  SHIGURE.Transport.Multilinear.Relative.left,
  SHIGURE.Transport.Multilinear.Relative.adjunction,
  SHIGURE.Transport.Multilinear.Relative.Example.source,
  SHIGURE.Transport.Multilinear.Relative.Example.single,
  SHIGURE.Transport.Multilinear.Relative.Example.accepts,
  SHIGURE.Transport.Multilinear.Relative.Example.rejects,
  SHIGURE.Transport.Multilinear.Relative.Example.image_eq_zero_iff,
  SHIGURE.Transport.Multilinear.Relative.Example.constant_value,
  SHIGURE.Transport.Multilinear.Relative.Example.remains,
  SHIGURE.Transport.Multilinear.Relative.Example.chooseFalse,
  SHIGURE.Transport.Multilinear.Relative.Example.separate,
  SHIGURE.Transport.Multilinear.Tree.evaluate,
  SHIGURE.Transport.Multilinear.Tree.evaluate_generator,
  SHIGURE.Transport.Multilinear.Tree.hom_ext,
  SHIGURE.Transport.Multilinear.Test.signature,
  SHIGURE.Transport.Multilinear.Test.trees,
  SHIGURE.Transport.Multilinear.Test.leaf,
  SHIGURE.Transport.Multilinear.Test.node_ne,
  SHIGURE.Transport.Multilinear.Test.zero_closed,
  SHIGURE.Transport.Multilinear.Test.oneSide,
  SHIGURE.Transport.Multilinear.Test.fails,
  SHIGURE.Transport.Multilinear.Test.survives,
  SHIGURE.Transport.Multilinear.factor,
  SHIGURE.Transport.Multilinear.project_factor,
  SHIGURE.Transport.Multilinear.project_ext,
  SHIGURE.Transport.Multilinear.Tree,
  SHIGURE.Transport.Multilinear.Tree.space,
  SHIGURE.Transport.Multilinear.Tree.basis,
  SHIGURE.Transport.Multilinear.Tree.graft,
  SHIGURE.Transport.Multilinear.Tree.graft_basis,
  SHIGURE.Transport.Multilinear.Tree.free,
  SHIGURE.Transport.Multilinear.Tree.generator,
  SHIGURE.Transport.Multilinear.Family,
  SHIGURE.Transport.Multilinear.Closed,
  SHIGURE.Transport.Multilinear.generated,
  SHIGURE.Transport.Multilinear.generated_mem,
  SHIGURE.Transport.Multilinear.contains,
  SHIGURE.Transport.Multilinear.closed_generated,
  SHIGURE.Transport.Multilinear.least,
  SHIGURE.Transport.Multilinear.unique_generated,
  SHIGURE.Transport.Multilinear.closed_kernel,
  SHIGURE.Transport.Multilinear.descend,
  SHIGURE.Transport.Multilinear.descend_apply,
  SHIGURE.Transport.Multilinear.Relative.ZeroLaw.target,
  SHIGURE.Transport.Multilinear.Relative.ZeroLaw.translation,
  SHIGURE.Transport.Multilinear.Relative.ZeroLaw.single,
  SHIGURE.Transport.Multilinear.Relative.ZeroLaw.before,
  SHIGURE.Transport.Multilinear.Relative.ZeroLaw.fails,
  SHIGURE.Transport.Multilinear.Relative.ZeroLaw.after,
  SHIGURE.Transport.Multilinear.Relative.values,
  SHIGURE.Transport.Multilinear.Relative.evaluate,
  SHIGURE.Transport.Multilinear.Relative.eval_gen,
  SHIGURE.Transport.Multilinear.Relative.vanishes,
  SHIGURE.Transport.Multilinear.Relative.lift,
  SHIGURE.Transport.Multilinear.Relative.lift_image,
  SHIGURE.Transport.Multilinear.Relative.satisfies,
  SHIGURE.Transport.Multilinear.Relative.model,
  SHIGURE.Transport.Multilinear.Relative.image,
  SHIGURE.Transport.Multilinear.Relative.insert,
  SHIGURE.Transport.Multilinear.Relative.unitHom,
  SHIGURE.Transport.Multilinear.Relative.unit,
  SHIGURE.Transport.Multilinear.Relative.unit_image,
  SHIGURE.Transport.Multilinear.quotient,
  SHIGURE.Transport.Multilinear.project,
  SHIGURE.Transport.Multilinear.project_apply,
  SHIGURE.Transport.Multilinear.project_surjective,
  SHIGURE.Transport.Multilinear.Relative.leaves,
  SHIGURE.Transport.Multilinear.Relative.raw,
  SHIGURE.Transport.Multilinear.Relative.gen,
  SHIGURE.Transport.Multilinear.Relative.reduct,
  SHIGURE.Transport.Multilinear.Relative.Relation,
  SHIGURE.Transport.Multilinear.Relative.closed,
  SHIGURE.Transport.Multilinear.Relative.kills,
  SHIGURE.Transport.Multilinear.mapSorts_surjective,
  SHIGURE.Transport.Multilinear.holds_of_surjective,
  SHIGURE.Transport.Multilinear.Relative.left_obj,
  SHIGURE.Transport.Multilinear.Relative.unit_apply,
  SHIGURE.Transport.Multilinear.Relative.left_map,
  SHIGURE.Transport.Multilinear.Relative.counit_apply,
  SHIGURE.Transport.Multilinear.Relative.pre,
  SHIGURE.Transport.Multilinear.Relative.triangles
]

end SHIGURE.AxiomAudit.Part5TreeAdjunction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5TreeAdjunction
