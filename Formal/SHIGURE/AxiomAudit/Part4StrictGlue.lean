import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.AssemblyCharts
import Formal.SHIGURE.Part4.Ariadne.AssemblyCompare
import Formal.SHIGURE.Part4.Ariadne.AssemblyData
import Formal.SHIGURE.Part4.Ariadne.AssemblyEdgeTest
import Formal.SHIGURE.Part4.Ariadne.AssemblyExample
import Formal.SHIGURE.Part4.Ariadne.AssemblyFamily
import Formal.SHIGURE.Part4.Ariadne.AssemblyGroupoid
import Formal.SHIGURE.Part4.Ariadne.AssemblyRead
import Formal.SHIGURE.Part4.Ariadne.AssemblyScope
import Formal.SHIGURE.Part4.Ariadne.AssemblyVertexTest

/-! # Kernel audit for strict composition in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4StrictGlue

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Assembly.generate,
  SHIGURE.Ariadne.Assembly.members,
  SHIGURE.Ariadne.Assembly.members_external,
  SHIGURE.Ariadne.Assembly.Chart.allowed_iff,
  SHIGURE.Ariadne.Assembly.agree_iff,
  SHIGURE.Ariadne.Assembly.match_iff,
  SHIGURE.Ariadne.Assembly.Chart,
  SHIGURE.Ariadne.Assembly.Chart.Obj,
  SHIGURE.Ariadne.Assembly.Chart.value,
  SHIGURE.Ariadne.Assembly.Chart.Allowed,
  SHIGURE.Ariadne.Assembly.Chart.put,
  SHIGURE.Ariadne.Assembly.Chart.get,
  SHIGURE.Ariadne.ReferenceExample.loopPair,
  SHIGURE.Ariadne.ReferenceExample.loopPair_iff,
  SHIGURE.Ariadne.ReferenceExample.repeatGlue,
  SHIGURE.Ariadne.ReferenceExample.distinct_pair,
  SHIGURE.Ariadne.ReferenceExample.repeatedChart,
  SHIGURE.Ariadne.ReferenceExample.repeated_cover,
  SHIGURE.Ariadne.ReferenceExample.repeatPoint,
  SHIGURE.Ariadne.ReferenceExample.repeat_value,
  SHIGURE.Ariadne.ReferenceExample.repeat_permission,
  SHIGURE.Ariadne.Assembly.Agree,
  SHIGURE.Ariadne.Assembly.Glue,
  SHIGURE.Ariadne.Assembly.Match,
  SHIGURE.Ariadne.Assembly.Arrow,
  SHIGURE.Ariadne.Assembly.Arrow.ext,
  SHIGURE.Ariadne.Assembly.Glue.groupoid,
  SHIGURE.Ariadne.Assembly.Arrow.id_part,
  SHIGURE.Ariadne.Assembly.Arrow.comp_part,
  SHIGURE.Ariadne.Assembly.Arrow.inv_part,
  SHIGURE.Ariadne.Assembly.Arrow.category_inv_part,
  SHIGURE.Ariadne.Assembly.Chart.get_put,
  SHIGURE.Ariadne.Assembly.Chart.put_get,
  SHIGURE.Ariadne.Assembly.Chart.get_app,
  SHIGURE.Ariadne.Assembly.Chart.get_shared,
  SHIGURE.Ariadne.Assembly.Chart.get_candidate,
  SHIGURE.Ariadne.Assembly.Chart.allowed_mono,
  SHIGURE.Ariadne.Assembly.Chart.value_move,
  SHIGURE.Ariadne.Assembly.Chart.allowed_move_iff,
  SHIGURE.Ariadne.Assembly.Chart.Scoped,
  SHIGURE.Ariadne.Assembly.Chart.scopedGroupoid,
  SHIGURE.Ariadne.Assembly.Chart.scopedHomEquiv,
  SHIGURE.Ariadne.Assembly.Chart.widen,
  SHIGURE.Ariadne.Assembly.Chart.widen_hom,
  SHIGURE.Ariadne.ReferenceExample.repeatShift,
  SHIGURE.Ariadne.ReferenceExample.repeat_match_iff,
  SHIGURE.Ariadne.ReferenceExample.repeat_match_test
]

end SHIGURE.AxiomAudit.Part4StrictGlue

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4StrictGlue
