import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextChecked
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextComparison
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextData
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextEdges
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextExample
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextLift
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextPolynomial
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextSheaf
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextTensor
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextTests

/-! # Kernel audit for declaration comparisons in the realization categories of Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4WholeContext

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transition.Change.test,
  SHIGURE.Transition.Change.read,
  SHIGURE.Transition.Change.liftChecked,
  SHIGURE.Transition.Change.liftCheckedIso,
  SHIGURE.Transition.Change.liftChecked_equiv,
  SHIGURE.WholeContext.Presentation.patches,
  SHIGURE.WholeContext.Presentation.patchesIso,
  SHIGURE.WholeContext.Presentation.compare,
  SHIGURE.WholeContext.Presentation.compare_obj,
  SHIGURE.WholeContext.Presentation.compare_map,
  SHIGURE.WholeContext.Presentation.compare_equiv,
  SHIGURE.WholeContext.Presentation,
  SHIGURE.WholeContext.Presentation.Charts,
  SHIGURE.WholeContext.Presentation.intersection,
  SHIGURE.WholeContext.Presentation.Overlaps,
  SHIGURE.WholeContext.Presentation.source,
  SHIGURE.WholeContext.Presentation.target,
  SHIGURE.WholeContext.Presentation.Raw,
  SHIGURE.WholeContext.Presentation.change,
  SHIGURE.WholeContext.Presentation.valid,
  SHIGURE.WholeContext.Presentation.endpoint,
  SHIGURE.WholeContext.Presentation.compare_edge,
  SHIGURE.WholeContext.Presentation.compare_edge_eqToHom,
  SHIGURE.WholeContext.Presentation.fixedMap,
  SHIGURE.WholeContext.Example.direct,
  SHIGURE.WholeContext.Example.direct_equiv,
  SHIGURE.WholeContext.Example.contrast,
  SHIGURE.Transition.Change.liftAt,
  SHIGURE.Transition.Change.liftAtIso,
  SHIGURE.Transition.Change.liftAt_comm,
  SHIGURE.Transition.Change.liftCharts,
  SHIGURE.Transition.Change.liftChartsIso,
  SHIGURE.PolySupport.wholeContext,
  SHIGURE.PolySupport.compare_equiv,
  SHIGURE.PolySupport.compare_map,
  SHIGURE.PolySupport.compare_edge,
  SHIGURE.SheafSupport.inverseRestrictionIso,
  SHIGURE.SheafSupport.presentation,
  SHIGURE.SheafSupport.compare_equiv,
  SHIGURE.SheafSupport.compare_obj,
  SHIGURE.SheafSupport.compare_map_onSort,
  SHIGURE.TensorSupport.wholeContext,
  SHIGURE.TensorSupport.compare_equiv,
  SHIGURE.TensorSupport.compare_map,
  SHIGURE.TensorSupport.compare_edge,
  SHIGURE.WholeContext.Presentation.component,
  SHIGURE.WholeContext.Presentation.valid_iff,
  SHIGURE.WholeContext.Presentation.transport,
  SHIGURE.WholeContext.Presentation.fullyFaithful
]

end SHIGURE.AxiomAudit.Part4WholeContext

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4WholeContext
