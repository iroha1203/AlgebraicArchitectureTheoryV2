import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentCompletion
import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentData
import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentExample
import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentExchange
import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentVertices
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentData
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentExample
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentExchange
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentFull
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentLift

/-! # Kernel audit for descent of marked records and diagrams in Theorem 10.8 -/

namespace SHIGURE.AxiomAudit.Part4DiagramDescent

/-- The Section 10.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DiagramDescent.completion,
  SHIGURE.DiagramDescent.recover,
  SHIGURE.DiagramDescent.diagrams,
  SHIGURE.DiagramDescent.ordinary,
  SHIGURE.DiagramDescent.effective,
  SHIGURE.DiagramDescent.Example.nonfull,
  SHIGURE.DiagramDescent.Example.collision,
  SHIGURE.DiagramDescent.descend_vertex,
  SHIGURE.DiagramDescent.exchange,
  SHIGURE.DiagramDescent.vertex,
  SHIGURE.DiagramDescent.fixed,
  SHIGURE.DiagramDescent.vertices,
  SHIGURE.DiagramDescent.vertexIso,
  SHIGURE.DiagramDescent.edge,
  SHIGURE.DiagramDescent.liftDiagram,
  SHIGURE.MarkedDescent.restrict,
  SHIGURE.MarkedDescent.local_mark,
  SHIGURE.MarkedDescent.onRestriction,
  SHIGURE.MarkedDescent.onRestriction_hom,
  SHIGURE.MarkedDescent.mark,
  SHIGURE.MarkedDescent.mark_formula,
  SHIGURE.MarkedDescent.essSurj,
  SHIGURE.MarkedDescent.isEquivalence,
  SHIGURE.MarkedDescent.Example.labels,
  SHIGURE.MarkedDescent.Example.swap,
  SHIGURE.MarkedDescent.Example.chosen,
  SHIGURE.MarkedDescent.Example.comparison,
  SHIGURE.MarkedDescent.Example.failure,
  SHIGURE.MarkedDescent.Example.restrict_swap,
  SHIGURE.MarkedDescent.order,
  SHIGURE.MarkedDescent.exchange,
  SHIGURE.MarkedDescent.forget_exchange,
  SHIGURE.MarkedDescent.preserves_mark,
  SHIGURE.MarkedDescent.faithful,
  SHIGURE.MarkedDescent.full,
  SHIGURE.MarkedDescent.recover,
  SHIGURE.MarkedDescent.recover_obj,
  SHIGURE.MarkedDescent.recover_localIso_hom_fst
]

end SHIGURE.AxiomAudit.Part4DiagramDescent

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4DiagramDescent
