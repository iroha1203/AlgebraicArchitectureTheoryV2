import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeCover
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeFinite
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeGraph
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeLayout
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeNames
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapePart
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapePermissionExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeProject
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeSupport
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeWord

/-! # Kernel audit for the subdivision of an internal edge in Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionShape

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.covers,
  SHIGURE.Ariadne.Subdivision.external_eq,
  SHIGURE.Ariadne.Subdivision.internal,
  SHIGURE.Ariadne.Subdivision.loop,
  SHIGURE.Ariadne.Subdivision.loop_lengths,
  SHIGURE.Ariadne.Subdivision.loop_script,
  SHIGURE.Ariadne.Subdivision.vertices,
  SHIGURE.Ariadne.Subdivision.faceNames,
  SHIGURE.Ariadne.Subdivision.triple_names,
  SHIGURE.Ariadne.Subdivision.shape_finite,
  SHIGURE.Ariadne.Subdivision.Node,
  SHIGURE.Ariadne.Subdivision.Rest,
  SHIGURE.Ariadne.Subdivision.Link,
  SHIGURE.Ariadne.Subdivision.graph,
  SHIGURE.Ariadne.Subdivision.keep,
  SHIGURE.Ariadne.Subdivision.first,
  SHIGURE.Ariadne.Subdivision.second,
  SHIGURE.Ariadne.Subdivision.pair,
  SHIGURE.Ariadne.Subdivision.layout,
  SHIGURE.Ariadne.Subdivision.always_iff,
  SHIGURE.Ariadne.Subdivision.free,
  SHIGURE.Ariadne.Subdivision.remaining,
  SHIGURE.Ariadne.Subdivision.candidate,
  SHIGURE.Ariadne.Subdivision.scope,
  SHIGURE.Ariadne.Subdivision.mem_scope,
  SHIGURE.Ariadne.Subdivision.scope_mono,
  SHIGURE.Ariadne.Subdivision.names,
  SHIGURE.Ariadne.Subdivision.keep_injective,
  SHIGURE.Ariadne.Subdivision.cases_edge,
  SHIGURE.Ariadne.Subdivision.keep_ne_first,
  SHIGURE.Ariadne.Subdivision.keep_ne_second,
  SHIGURE.Ariadne.Subdivision.first_ne_second,
  SHIGURE.Ariadne.Subdivision.points,
  SHIGURE.Ariadne.Subdivision.endpoints,
  SHIGURE.Ariadne.Subdivision.part,
  SHIGURE.Ariadne.Subdivision.part_old,
  SHIGURE.Ariadne.Subdivision.part_keep,
  SHIGURE.Ariadne.Subdivision.outside,
  SHIGURE.Ariadne.Subdivision.inside,
  SHIGURE.Ariadne.Subdivision.sample,
  SHIGURE.Ariadne.Subdivision.eligible,
  SHIGURE.Ariadne.Subdivision.loop_outside,
  SHIGURE.Ariadne.Subdivision.project,
  SHIGURE.Ariadne.Subdivision.project_keep,
  SHIGURE.Ariadne.Subdivision.project_first,
  SHIGURE.Ariadne.Subdivision.project_second,
  SHIGURE.Ariadne.Subdivision.project_surjective,
  SHIGURE.Ariadne.Subdivision.project_eq,
  SHIGURE.Ariadne.Subdivision.along_word,
  SHIGURE.Ariadne.Subdivision.along_iff,
  SHIGURE.Ariadne.Subdivision.during_iff,
  SHIGURE.Ariadne.Subdivision.word,
  SHIGURE.Ariadne.Subdivision.word_self,
  SHIGURE.Ariadne.Subdivision.word_other,
  SHIGURE.Ariadne.Subdivision.insert,
  SHIGURE.Ariadne.Subdivision.extra,
  SHIGURE.Ariadne.Subdivision.shape
]

end SHIGURE.AxiomAudit.Part4SubdivisionShape

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionShape
