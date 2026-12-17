import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.TreeData
import Formal.SHIGURE.Part4.Ariadne.TreeEnds
import Formal.SHIGURE.Part4.Ariadne.TreeExample
import Formal.SHIGURE.Part4.Ariadne.TreeInverse
import Formal.SHIGURE.Part4.Ariadne.TreeMixed
import Formal.SHIGURE.Part4.Ariadne.TreePath
import Formal.SHIGURE.Part4.Ariadne.TreeRun
import Formal.SHIGURE.Part4.Ariadne.TreeScope
import Formal.SHIGURE.Part4.Ariadne.TreeTest

/-! # Kernel audit for assembly trees in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Tree

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Tree.Forest,
  SHIGURE.Ariadne.Tree.leaves,
  SHIGURE.Ariadne.Tree.root_of_subsingleton,
  SHIGURE.Ariadne.Tree.root,
  SHIGURE.Ariadne.Tree.leftTree,
  SHIGURE.Ariadne.Tree.rightTree,
  SHIGURE.Ariadne.Tree.encode,
  SHIGURE.Ariadne.Tree.inverse,
  SHIGURE.Ariadne.Tree.read_route,
  SHIGURE.Ariadne.Tree.refine_after,
  SHIGURE.Ariadne.Tree.change_before,
  SHIGURE.Ariadne.Tree.Path,
  SHIGURE.Ariadne.Tree.Path.run,
  SHIGURE.Ariadne.Tree.Path.direct,
  SHIGURE.Ariadne.Tree.Path.commutes,
  SHIGURE.Ariadne.Tree.Path.inverse,
  SHIGURE.Ariadne.Tree.route,
  SHIGURE.Ariadne.Tree.run_parent,
  SHIGURE.Ariadne.Tree.order,
  SHIGURE.Ariadne.Tree.widen_route,
  SHIGURE.Ariadne.Tree.different_orders,
  SHIGURE.Ariadne.Tree.triple_order
]

end SHIGURE.AxiomAudit.Part4Tree

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Tree
