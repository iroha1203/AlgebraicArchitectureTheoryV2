import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.AxesClassical
import Formal.SHIGURE.Part4.DeformationsObstructions.AxesKoszul
import Formal.SHIGURE.Part4.DeformationsObstructions.AxesPlane
import Formal.SHIGURE.Part4.DeformationsObstructions.AxesPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.AxesTor

/-! # Kernel audit for the coordinate intersections of Example 12.10 -/

namespace SHIGURE.AxiomAudit.Part4Axes

/-- The Example 12.10 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.LawIntersection.Axes.planePoint,
  SHIGURE.LawIntersection.Axes.plane_coordinates,
  SHIGURE.LawIntersection.Axes.regular,
  SHIGURE.LawIntersection.Axes.reduced,
  SHIGURE.LawIntersection.Axes.bottom,
  SHIGURE.LawIntersection.Axes.topTerm,
  SHIGURE.LawIntersection.Axes.higher,
  SHIGURE.LawIntersection.Axes.differential,
  SHIGURE.LawIntersection.Axes.horizontal,
  SHIGURE.LawIntersection.Axes.vertical,
  SHIGURE.LawIntersection.Axes.horizontal_eq,
  SHIGURE.LawIntersection.Axes.evalAtYZero,
  SHIGURE.LawIntersection.Axes.evalAtYZero_mk,
  SHIGURE.LawIntersection.Axes.plane_regular,
  SHIGURE.LawIntersection.Axes.quotient_regular,
  SHIGURE.LawIntersection.Axes.plane_tor_vanish,
  SHIGURE.LawIntersection.Axes.plane_comparison,
  SHIGURE.LawIntersection.Axes.origin,
  SHIGURE.LawIntersection.Axes.origin_eq,
  SHIGURE.LawIntersection.Axes.residue,
  SHIGURE.LawIntersection.Axes.point,
  SHIGURE.LawIntersection.Axes.point_mk,
  SHIGURE.LawIntersection.Axes.reducedIso,
  SHIGURE.LawIntersection.Axes.reducedHomology,
  SHIGURE.LawIntersection.Axes.selfTor,
  SHIGURE.LawIntersection.Axes.selfTorField,
  SHIGURE.LawIntersection.Axes.self_nonzero,
  SHIGURE.LawIntersection.Axes.point_and_tor
]

end SHIGURE.AxiomAudit.Part4Axes

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Axes
