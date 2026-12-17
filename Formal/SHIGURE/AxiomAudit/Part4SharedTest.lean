import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SharedTestArrows
import Formal.SHIGURE.Part4.Ariadne.SharedTestCatalog
import Formal.SHIGURE.Part4.Ariadne.SharedTestChecks
import Formal.SHIGURE.Part4.Ariadne.SharedTestData
import Formal.SHIGURE.Part4.Ariadne.SharedTestEquality
import Formal.SHIGURE.Part4.Ariadne.SharedTestExample
import Formal.SHIGURE.Part4.Ariadne.SharedTestGlue
import Formal.SHIGURE.Part4.Ariadne.SharedTestObjects
import Formal.SHIGURE.Part4.Ariadne.SharedTestPermission

/-! # Kernel audit for finite matching tests in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4SharedTest

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.SharedTest.vertices_iff,
  SHIGURE.Ariadne.SharedTest.arrow_iff,
  SHIGURE.Ariadne.SharedTest.candidateTasks,
  SHIGURE.Ariadne.SharedTest.edgeTasks,
  SHIGURE.Ariadne.SharedTest.vertexTasks,
  SHIGURE.Ariadne.SharedTest.allowed,
  SHIGURE.Ariadne.SharedTest.edges,
  SHIGURE.Ariadne.SharedTest.vertices,
  SHIGURE.Ariadne.SharedTest.Candidates,
  SHIGURE.Ariadne.SharedTest.Edges,
  SHIGURE.Ariadne.SharedTest.Vertices,
  SHIGURE.Ariadne.SharedTest.finite,
  SHIGURE.Ariadne.SharedTest.same,
  SHIGURE.Ariadne.SharedTest.null_iff,
  SHIGURE.Ariadne.SharedTest.basis_rows,
  SHIGURE.Ariadne.ReferenceExample.scalarRows,
  SHIGURE.Ariadne.ReferenceExample.scalar_separates,
  SHIGURE.Ariadne.ReferenceExample.shared_edge_test,
  SHIGURE.Ariadne.ReferenceExample.shared_vertex_test,
  SHIGURE.Ariadne.SharedTest.accept,
  SHIGURE.Ariadne.SharedTest.accept_iff,
  SHIGURE.Ariadne.SharedTest.allowed_iff,
  SHIGURE.Ariadne.SharedTest.edges_iff,
  SHIGURE.Ariadne.ReferenceExample.permission_test
]

end SHIGURE.AxiomAudit.Part4SharedTest

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SharedTest
