import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleAmbient
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleCompose
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleConnected
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleGenerated
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleIdeal
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleLaw
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleMultiplier
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleNerve
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleOpen
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleRead
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleRing
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSections
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSpace
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSquare
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSquares
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleWhole

/-! # Kernel audit for the six-point example and its two ideals -/

namespace SHIGURE.AxiomAudit.Part4TriangleSpace

/-- The Example 12.14 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Triangle.ringTopology,
  SHIGURE.Triangle.discreteRing,
  SHIGURE.Triangle.ambient,
  SHIGURE.Triangle.distinct,
  SHIGURE.Triangle.post,
  SHIGURE.Triangle.post_eval,
  SHIGURE.Triangle.post_map,
  SHIGURE.Triangle.connected,
  SHIGURE.Triangle.overlap,
  SHIGURE.Triangle.empty,
  SHIGURE.Triangle.covered,
  SHIGURE.Triangle.generated_iff,
  SHIGURE.Triangle.generated_eq,
  SHIGURE.Triangle.mul_eta,
  SHIGURE.Triangle.mem_span_eta_iff,
  SHIGURE.Triangle.etaIdealEquiv,
  SHIGURE.Triangle.etaIdealEquiv_one,
  SHIGURE.Triangle.eta_add_eta,
  SHIGURE.Triangle.addOrderOf_eta,
  SHIGURE.Triangle.law,
  SHIGURE.Triangle.law_iff,
  SHIGURE.Triangle.law_cut,
  SHIGURE.Triangle.multiplier,
  SHIGURE.Triangle.multiplier_mul,
  SHIGURE.Triangle.span_iff,
  SHIGURE.Triangle.piece,
  SHIGURE.Triangle.proj,
  SHIGURE.Triangle.lift,
  SHIGURE.Triangle.nerve,
  SHIGURE.Triangle.J,
  SHIGURE.Triangle.W,
  SHIGURE.Triangle.U,
  SHIGURE.Triangle.covers,
  SHIGURE.Triangle.region,
  SHIGURE.Triangle.mem_region,
  SHIGURE.Triangle.eval,
  SHIGURE.Triangle.eval_map,
  SHIGURE.Triangle.eval_const,
  SHIGURE.Triangle.same,
  SHIGURE.Triangle.onConnected,
  SHIGURE.Triangle.restrict_connected,
  SHIGURE.Triangle.Ring,
  SHIGURE.Triangle.e,
  SHIGURE.Triangle.eta,
  SHIGURE.Triangle.e_mul_e,
  SHIGURE.Triangle.eta_mul_eta,
  SHIGURE.Triangle.eta_ne_zero,
  SHIGURE.Triangle.sections,
  SHIGURE.Triangle.sheaf,
  SHIGURE.Triangle.value,
  SHIGURE.Triangle.locally,
  SHIGURE.Triangle.ext,
  SHIGURE.Triangle.const,
  SHIGURE.Triangle.cut,
  SHIGURE.Triangle.Point,
  SHIGURE.Triangle.vertex,
  SHIGURE.Triangle.edge,
  SHIGURE.Triangle.size,
  SHIGURE.Triangle.topology,
  SHIGURE.Triangle.patch,
  SHIGURE.Triangle.edge_open,
  SHIGURE.Triangle.minimal,
  SHIGURE.Triangle.products_eq,
  SHIGURE.Triangle.square_eq,
  SHIGURE.Triangle.idempotent,
  SHIGURE.Triangle.nil,
  SHIGURE.Triangle.survives,
  SHIGURE.Triangle.meet,
  SHIGURE.Triangle.pair_connected,
  SHIGURE.Triangle.whole
]

end SHIGURE.AxiomAudit.Part4TriangleSpace

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TriangleSpace
