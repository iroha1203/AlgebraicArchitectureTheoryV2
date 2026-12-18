import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopArrowTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopBijection
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopCompare
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopCompose
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopCorrectionTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopDescent
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopDescentTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopEdges
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopEquivalence
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopExpression
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopFamily
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopFunctor
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopGlobal
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopGluing
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopGroupoid
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopIdentification
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopInduced
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopLocalTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNestedTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNestedViewTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopObject
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopOrdered
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopUnfold

/-! # Kernel audit for the nonabelian gluing equivalence of Proposition 12.18 -/

namespace SHIGURE.AxiomAudit.Part4LoopGluing

/-- The Proposition 12.18 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Banded.Loop.Test.moved,
  SHIGURE.Banded.Loop.Test.change_visible,
  SHIGURE.Banded.Loop.Test.endpoints,
  SHIGURE.Banded.Loop.View.unpack_comparison,
  SHIGURE.Banded.Loop.View.bijective,
  SHIGURE.Banded.Loop.View.vertices,
  SHIGURE.Banded.Loop.View.at_vertices,
  SHIGURE.Banded.Loop.View.comparison,
  SHIGURE.Banded.Loop.View.comparison_apply,
  SHIGURE.Banded.Loop.Fixed.identity,
  SHIGURE.Banded.Loop.Fixed.compose,
  SHIGURE.Banded.Loop.Fixed.reverse,
  SHIGURE.Banded.Loop.Test.same,
  SHIGURE.Banded.Loop.Test.exists_change,
  SHIGURE.Banded.Loop.Test.fails,
  SHIGURE.Banded.Loop.View.Pieces,
  SHIGURE.Banded.Loop.View.Match,
  SHIGURE.Banded.Loop.View.Descent,
  SHIGURE.Banded.Loop.View.matching,
  SHIGURE.Banded.Loop.View.separated,
  SHIGURE.Banded.Loop.Test.faithfulView,
  SHIGURE.Banded.Loop.Test.descent,
  SHIGURE.Banded.Loop.Test.exampleEquivalence,
  SHIGURE.Banded.Loop.Test.blindView,
  SHIGURE.Banded.Loop.Test.blind,
  SHIGURE.Banded.Loop.Test.mismatch,
  SHIGURE.Banded.Loop.ascending,
  SHIGURE.Banded.Loop.diagonal,
  SHIGURE.Banded.Loop.reverse,
  SHIGURE.Banded.Loop.View.realize_eq,
  SHIGURE.Banded.Loop.View.essential,
  SHIGURE.Banded.Loop.View.equivalence,
  SHIGURE.Banded.Loop.expression,
  SHIGURE.Banded.Loop.formula,
  SHIGURE.Banded.Loop.equation,
  SHIGURE.Banded.Loop.Family,
  SHIGURE.Banded.Loop.correct,
  SHIGURE.Banded.Loop.correct_apply,
  SHIGURE.Banded.Loop.atPair,
  SHIGURE.Banded.Loop.compose,
  SHIGURE.Banded.Loop.View.functor,
  SHIGURE.Banded.Loop.View.full,
  SHIGURE.Banded.Loop.View.faithful,
  SHIGURE.Banded.Loop.locally,
  SHIGURE.Banded.Loop.Global,
  SHIGURE.Banded.Loop.globalGroupoid,
  SHIGURE.Banded.Loop.Choices,
  SHIGURE.Banded.Loop.choices,
  SHIGURE.Banded.Loop.View,
  SHIGURE.Banded.Loop.from_global,
  SHIGURE.Banded.Loop.realizes,
  SHIGURE.Banded.Loop.gluing,
  SHIGURE.Banded.Loop.Fixed.groupoid,
  SHIGURE.Banded.Loop.Fixed.component,
  SHIGURE.Banded.Loop.Fixed.component_comp,
  SHIGURE.Banded.Loop.Fixed.compareVertices,
  SHIGURE.Banded.Loop.Fixed.read_vertices,
  SHIGURE.Banded.Loop.Fixed.change,
  SHIGURE.Banded.Loop.Fixed.changeIso,
  SHIGURE.Banded.Loop.Fixed.induced,
  SHIGURE.Banded.Loop.Fixed.edges_induced,
  SHIGURE.Banded.Loop.Fixed.entry_induced,
  SHIGURE.Banded.Loop.Test.labels,
  SHIGURE.Banded.Loop.Test.labeled,
  SHIGURE.Banded.Loop.Test.proper,
  SHIGURE.Banded.Loop.Test.Nested.cover,
  SHIGURE.Banded.Loop.Test.Nested.top,
  SHIGURE.Banded.Loop.Test.Nested.data,
  SHIGURE.Banded.Loop.Test.Nested.based,
  SHIGURE.Banded.Loop.Test.Nested.read,
  SHIGURE.Banded.Loop.Test.Nested.effective,
  SHIGURE.Banded.Loop.Test.Nested.view,
  SHIGURE.Banded.Loop.Test.Nested.descent,
  SHIGURE.Banded.Loop.Test.Nested.changes,
  SHIGURE.Banded.Loop.Test.Nested.comparison,
  SHIGURE.Banded.Loop.Fixed,
  SHIGURE.Banded.Loop.Fixed.edges,
  SHIGURE.Banded.Loop.Fixed.coherent,
  SHIGURE.Banded.Loop.Fixed.Vertices,
  SHIGURE.Banded.Loop.Fixed.atVertex,
  SHIGURE.Banded.Loop.Fixed.atVertex_apply,
  SHIGURE.Banded.Loop.Fixed.Arrow,
  SHIGURE.Banded.Loop.Fixed.ext,
  SHIGURE.Banded.Loop.Ordered,
  SHIGURE.Banded.Loop.ordered_iff,
  SHIGURE.Banded.Loop.all_iff,
  SHIGURE.Banded.Loop.View.unpack,
  SHIGURE.Banded.Loop.View.unpack_apply,
  SHIGURE.Banded.Loop.View.cut_unpack,
  SHIGURE.Banded.Loop.View.unpack_match
]

end SHIGURE.AxiomAudit.Part4LoopGluing

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LoopGluing
