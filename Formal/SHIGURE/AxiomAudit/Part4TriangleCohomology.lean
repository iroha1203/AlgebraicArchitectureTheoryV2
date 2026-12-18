import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleClass
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleClosed
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleEncode
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleEntries
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleExact
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleLabels
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleLow
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleNonzero
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleRepeat
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSigned
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleTriple

/-! # Kernel audit for the degree-one computation of Example 12.14 -/

namespace SHIGURE.AxiomAudit.Part4TriangleCohomology

/-- The Example 12.14 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Triangle.Cohomology.generator,
  SHIGURE.Triangle.Cohomology.generator_value,
  SHIGURE.Triangle.Cohomology.read,
  SHIGURE.Triangle.Cohomology.read_class,
  SHIGURE.Triangle.Cohomology.iso,
  SHIGURE.Triangle.Cohomology.closed_iff,
  SHIGURE.Triangle.Cohomology.write,
  SHIGURE.Triangle.Cohomology.component_write,
  SHIGURE.Triangle.Cohomology.write_bijective,
  SHIGURE.Triangle.Cohomology.pairs,
  SHIGURE.Triangle.Cohomology.fill,
  SHIGURE.Triangle.Cohomology.fill_closed,
  SHIGURE.Triangle.Cohomology.recover,
  SHIGURE.Triangle.Cohomology.restore,
  SHIGURE.Triangle.Cohomology.Cycles,
  SHIGURE.Triangle.Cohomology.signed,
  SHIGURE.Triangle.Cohomology.exact_iff,
  SHIGURE.Triangle.Cohomology.Array1,
  SHIGURE.Triangle.Cohomology.arrayEquiv,
  SHIGURE.Triangle.Cohomology.table,
  SHIGURE.Triangle.Cohomology.table_apply,
  SHIGURE.Triangle.Cohomology.differences,
  SHIGURE.Triangle.Cohomology.trivial,
  SHIGURE.Triangle.Cohomology.single,
  SHIGURE.Triangle.Cohomology.pair,
  SHIGURE.Triangle.Cohomology.M,
  SHIGURE.Triangle.Cohomology.C,
  SHIGURE.Triangle.Cohomology.witness,
  SHIGURE.Triangle.Cohomology.witness_value,
  SHIGURE.Triangle.Cohomology.nonzero,
  SHIGURE.Triangle.Cohomology.outside,
  SHIGURE.Triangle.Cohomology.repeated,
  SHIGURE.Triangle.Cohomology.alternating,
  SHIGURE.Triangle.Cohomology.total,
  SHIGURE.Triangle.Cohomology.kills,
  SHIGURE.Triangle.Cohomology.primitive,
  SHIGURE.Triangle.Cohomology.last,
  SHIGURE.Triangle.Cohomology.constant_zero,
  SHIGURE.Triangle.Cohomology.discrepancy,
  SHIGURE.Triangle.Cohomology.triple
]

end SHIGURE.AxiomAudit.Part4TriangleCohomology

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TriangleCohomology
