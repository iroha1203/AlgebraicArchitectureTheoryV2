import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleAction
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleConstant
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleDifference
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleEtaSections
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleEtaValues
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleImage
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleInduced
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleLift
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleNormal
import Formal.SHIGURE.Part4.DeformationsObstructions.TrianglePostMap
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleReduced
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleRepresentatives
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSheaf
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleTwoLaws

/-! # Kernel audit for the quotient sheaves and the action of the conormal line -/

namespace SHIGURE.AxiomAudit.Part4TriangleQuotient

/-- The Example 12.14 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Triangle.solutions,
  SHIGURE.Triangle.action,
  SHIGURE.Triangle.Thick,
  SHIGURE.Triangle.infinitesimal,
  SHIGURE.Triangle.translation,
  SHIGURE.Triangle.exactly_two,
  SHIGURE.Triangle.constant,
  SHIGURE.Triangle.constant_map,
  SHIGURE.Triangle.constant_one,
  SHIGURE.Triangle.constant_bijective,
  SHIGURE.Triangle.globalLine,
  SHIGURE.Triangle.difference,
  SHIGURE.Triangle.distinct_lifts,
  SHIGURE.Triangle.infinitesimal_ne,
  SHIGURE.Triangle.multiples,
  SHIGURE.Triangle.multiples_bijective,
  SHIGURE.Triangle.line,
  SHIGURE.Triangle.line_map,
  SHIGURE.Triangle.basis,
  SHIGURE.Triangle.basis_one,
  SHIGURE.Triangle.basis_injective,
  SHIGURE.Triangle.coefficient,
  SHIGURE.Triangle.recover,
  SHIGURE.Triangle.eta_image,
  SHIGURE.Triangle.e_image,
  SHIGURE.Triangle.induced_apply,
  SHIGURE.Triangle.bijective,
  SHIGURE.Triangle.rawIso,
  SHIGURE.Triangle.onto,
  SHIGURE.Triangle.lifts,
  SHIGURE.Triangle.domain,
  SHIGURE.Triangle.connecting_zero,
  SHIGURE.Triangle.normal,
  SHIGURE.Triangle.includeNormal,
  SHIGURE.Triangle.send,
  SHIGURE.Triangle.send_apply,
  SHIGURE.Triangle.send_map,
  SHIGURE.Triangle.push,
  SHIGURE.Triangle.push_eval,
  SHIGURE.Triangle.push_onto,
  SHIGURE.Triangle.reduced,
  SHIGURE.Triangle.reducedTopology,
  SHIGURE.Triangle.discreteReduced,
  SHIGURE.Triangle.residue,
  SHIGURE.Triangle.push_zero,
  SHIGURE.Triangle.induced,
  SHIGURE.Triangle.inclusion_injective,
  SHIGURE.Triangle.thick_onto,
  SHIGURE.Triangle.send_zero,
  SHIGURE.Triangle.send_onto,
  SHIGURE.Triangle.raw_sheaf,
  SHIGURE.Triangle.quotientIso,
  SHIGURE.Triangle.quotient_map,
  SHIGURE.Triangle.representatives,
  SHIGURE.Triangle.e_trivial,
  SHIGURE.Triangle.etaNormal
]

end SHIGURE.AxiomAudit.Part4TriangleQuotient

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TriangleQuotient
