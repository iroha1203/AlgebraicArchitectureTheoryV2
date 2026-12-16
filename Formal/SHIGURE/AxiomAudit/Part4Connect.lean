import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ConnectData
import Formal.SHIGURE.Part4.Ariadne.ConnectDifferential
import Formal.SHIGURE.Part4.Ariadne.ConnectExample
import Formal.SHIGURE.Part4.Ariadne.ConnectLift
import Formal.SHIGURE.Part4.Ariadne.ConnectTest
import Formal.SHIGURE.Part4.Ariadne.ConnectValue

/-! # Kernel audit for the connecting morphism of Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4Connect

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Connect.connecting,
  SHIGURE.Ariadne.Connect.negativePair,
  SHIGURE.Ariadne.Connect.negativePair_coordinates,
  SHIGURE.Ariadne.Connect.closed,
  SHIGURE.Ariadne.Connect.defectClass,
  SHIGURE.Ariadne.Connect.coordinates_d,
  SHIGURE.Ariadne.Connect.piece_d,
  SHIGURE.Ariadne.Connect.lift_d,
  SHIGURE.Ariadne.ReferenceExample.doubleWhole,
  SHIGURE.Ariadne.ReferenceExample.constantLoops_connect_zero,
  SHIGURE.Ariadne.ReferenceExample.negative_ne,
  SHIGURE.Ariadne.Connect.lift_image,
  SHIGURE.Ariadne.ReferenceExample.constantLoops_connect_kernel,
  SHIGURE.Ariadne.Connect.value
]

end SHIGURE.AxiomAudit.Part4Connect

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Connect
