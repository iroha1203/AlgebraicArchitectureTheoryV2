import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.ReductArguments
import Formal.SHIGURE.Part5.Transport.ReductCoefficients
import Formal.SHIGURE.Part5.Transport.ReductEdges
import Formal.SHIGURE.Part5.Transport.ReductFunctor
import Formal.SHIGURE.Part5.Transport.ReductGraph
import Formal.SHIGURE.Part5.Transport.ReductLineArrow
import Formal.SHIGURE.Part5.Transport.ReductLineEntries
import Formal.SHIGURE.Part5.Transport.ReductLineGraphs
import Formal.SHIGURE.Part5.Transport.ReductLineTest
import Formal.SHIGURE.Part5.Transport.ReductLines
import Formal.SHIGURE.Part5.Transport.ReductMatches
import Formal.SHIGURE.Part5.Transport.ReductNormal
import Formal.SHIGURE.Part5.Transport.ReductOperations
import Formal.SHIGURE.Part5.Transport.ReductPins
import Formal.SHIGURE.Part5.Transport.ReductPreserves
import Formal.SHIGURE.Part5.Transport.ReductProper
import Formal.SHIGURE.Part5.Transport.ReductSpecified
import Formal.SHIGURE.Part5.Transport.ReductSpecifiedNormal
import Formal.SHIGURE.Part5.Transport.ReductSquare
import Formal.SHIGURE.Part5.Transport.ReductTerms
import Formal.SHIGURE.Part5.Transport.ReductTest
import Formal.SHIGURE.Part5.Transport.ReductUnit
import Formal.SHIGURE.Part5.Transport.ReductVertex

/-! # 第14章 §14.5　全生記録の比較の宣言制限の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Reduct

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Constraint.Reduct.selectedNames_matches,
  SHIGURE.Transport.Constraint.Reduct.all_id,
  SHIGURE.Transport.Constraint.Reduct.all_comp,
  SHIGURE.Transport.Constraint.Reduct.raw_id,
  SHIGURE.Transport.Constraint.Reduct.raw_comp,
  SHIGURE.Transport.Constraint.Reduct.all_coefficient_square,
  SHIGURE.Transport.Constraint.Reduct.raw_coefficient_square,
  SHIGURE.Transport.Constraint.Reduct.square,
  SHIGURE.Transport.Constraint.Reduct.parameter,
  SHIGURE.Transport.Constraint.Reduct.restrictAll,
  SHIGURE.Transport.Constraint.Reduct.restrictRaw,
  SHIGURE.Transport.Constraint.Reduct.comparison_heq,
  SHIGURE.Transport.Constraint.Reduct.graph_cut,
  SHIGURE.Transport.Constraint.Reduct.primitive,
  SHIGURE.Transport.Constraint.Reduct.Lines.arrow,
  SHIGURE.Transport.Constraint.Reduct.Lines.arrow_cut,
  SHIGURE.Transport.Constraint.Reduct.Lines.accepted_mod_two,
  SHIGURE.Transport.Constraint.Reduct.Lines.entry,
  SHIGURE.Transport.Constraint.Reduct.Lines.accepts_before,
  SHIGURE.Transport.Constraint.Reduct.Lines.check_entry,
  SHIGURE.Transport.Constraint.Reduct.Lines.integer,
  SHIGURE.Transport.Constraint.Reduct.Lines.agree,
  SHIGURE.Transport.Constraint.Reduct.Lines.source,
  SHIGURE.Transport.Constraint.Reduct.Lines.linear,
  SHIGURE.Transport.Constraint.Reduct.Lines.target,
  SHIGURE.Transport.Constraint.Reduct.Lines.accepts,
  SHIGURE.Transport.Constraint.Reduct.Lines.stable,
  SHIGURE.Transport.Constraint.Reduct.Lines.all,
  SHIGURE.Transport.Constraint.Reduct.Lines.commute,
  SHIGURE.Transport.Constraint.Reduct.Lines.allowed,
  SHIGURE.Transport.Constraint.Reduct.Lines.symbols,
  SHIGURE.Transport.Constraint.Reduct.Lines.two,
  SHIGURE.Transport.Constraint.Reduct.Lines.keepOne,
  SHIGURE.Transport.Constraint.Reduct.Lines.path_closed,
  SHIGURE.Transport.Constraint.Reduct.Lines.plan,
  SHIGURE.Transport.Constraint.Reduct.forward,
  SHIGURE.Transport.Constraint.Reduct.structural,
  SHIGURE.Transport.Constraint.Reduct.qualified_select,
  SHIGURE.Transport.Constraint.Reduct.valid_comparison,
  SHIGURE.Transport.Constraint.Reduct.embed,
  SHIGURE.Transport.Constraint.Reduct.embed_select,
  SHIGURE.Transport.Constraint.Reduct.operation_evaluates,
  SHIGURE.Transport.Constraint.Reduct.pins_source,
  SHIGURE.Transport.Constraint.Reduct.pins_target,
  SHIGURE.Transport.Constraint.Reduct.pins_fixed,
  SHIGURE.Transport.Constraint.Reduct.restrict_preserves,
  SHIGURE.Transport.Constraint.Reduct.Fixture.good,
  SHIGURE.Transport.Constraint.Reduct.Fixture.bad,
  SHIGURE.Transport.Constraint.Reduct.Fixture.before,
  SHIGURE.Transport.Constraint.Reduct.Fixture.after,
  SHIGURE.Transport.Constraint.Reduct.Fixture.correct,
  SHIGURE.Transport.Constraint.Reduct.Fixture.wrong,
  SHIGURE.Transport.Constraint.Reduct.Fixture.rejected,
  SHIGURE.Transport.Constraint.Reduct.specified_square,
  SHIGURE.Transport.Constraint.Reduct.specified_normal,
  SHIGURE.Transport.Constraint.Reduct.all_square,
  SHIGURE.Transport.Constraint.Reduct.raw_square,
  SHIGURE.Transport.Constraint.Reduct.original,
  SHIGURE.Transport.Constraint.Reduct.chosen,
  SHIGURE.Transport.Constraint.Reduct.retype,
  SHIGURE.Transport.Constraint.Reduct.retype_base,
  SHIGURE.Transport.Constraint.Reduct.selected,
  SHIGURE.Transport.Constraint.Reduct.Fixture.invalid,
  SHIGURE.Transport.Constraint.Reduct.Fixture.structural_only,
  SHIGURE.Transport.Constraint.Reduct.Fixture.bad_after,
  SHIGURE.Transport.Constraint.Reduct.Fixture.separated,
  SHIGURE.Transport.Constraint.Reduct.units_select,
  SHIGURE.Transport.Constraint.Reduct.qualified,
  SHIGURE.Transport.Constraint.Reduct.coefficients_cut,
  SHIGURE.Transport.Constraint.Reduct.vertex_cut
]

end SHIGURE.AxiomAudit.Part5Reduct

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Reduct
