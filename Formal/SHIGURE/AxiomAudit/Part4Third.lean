import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdContract
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdExact
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdFree
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdFunctor
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdInsert
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdPair
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdSection
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdStage

/-! # Kernel audit for the additional resolution of absolute forms in C.1 -/

namespace SHIGURE.AxiomAudit.Part4Third

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.Third.exact_signed,
  SHIGURE.Transitivity.Third.last_exact,
  SHIGURE.Transitivity.Third.vertex_exact,
  SHIGURE.Transitivity.Third.parallel,
  SHIGURE.Transitivity.Third.onto,
  SHIGURE.Transitivity.Third.zero_exact,
  SHIGURE.Transitivity.Third.succ_exact,
  SHIGURE.Transitivity.Third.free_vertex,
  SHIGURE.Transitivity.Third.tower,
  SHIGURE.Transitivity.Third.lift,
  SHIGURE.Transitivity.Third.towerMap,
  SHIGURE.Transitivity.Third.resolve,
  SHIGURE.Transitivity.Third.forms,
  SHIGURE.Transitivity.Third.augmentation,
  SHIGURE.Transitivity.Third.edge_square,
  SHIGURE.Transitivity.Third.edge_natural,
  SHIGURE.Transitivity.Third.insert,
  SHIGURE.Transitivity.Third.insert_face,
  SHIGURE.Transitivity.Third.insert_first,
  SHIGURE.Transitivity.Third.insert_last,
  SHIGURE.Transitivity.Third.chain,
  SHIGURE.Transitivity.Third.pair_onto,
  SHIGURE.Transitivity.Third.pair_zero,
  SHIGURE.Transitivity.Third.pair_succ,
  SHIGURE.Transitivity.Third.pairSection,
  SHIGURE.Transitivity.Third.pairSection_spec,
  SHIGURE.Transitivity.Third.single,
  SHIGURE.Transitivity.Third.diag,
  SHIGURE.Transitivity.Third.top,
  SHIGURE.Transitivity.Third.absolute_top,
  SHIGURE.Transitivity.Third.layer,
  SHIGURE.Transitivity.Third.actLayer,
  SHIGURE.Transitivity.Third.edge,
  SHIGURE.Transitivity.Third.sectionEdge,
  SHIGURE.Transitivity.Third.section_edge
]

end SHIGURE.AxiomAudit.Part4Third

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Third
