import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesAssemble
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesChange
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesData
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesExample
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesMaps
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesResidual
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesTransport
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesUnitExample

/-! # Kernel audit for residual mixed equations in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4ManyAxes

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transition.Family.assembleIso,
  SHIGURE.Transition.Family.assemble,
  SHIGURE.Transition.Family.assemble_app,
  SHIGURE.Transition.Face.simultaneous,
  SHIGURE.Transition.Face.read_component,
  SHIGURE.Transition.Face,
  SHIGURE.Transition.Face.grid,
  SHIGURE.Transition.Face.combine,
  SHIGURE.Transition.Face.mixed_iff,
  SHIGURE.Transition.Face.simultaneous_isEquivalence,
  SHIGURE.Transition.Face.simultaneous_map,
  SHIGURE.Transition.Grid.Example.faces,
  SHIGURE.Transition.Grid.Example.vertical,
  SHIGURE.Transition.Grid.Example.residual_contrast,
  SHIGURE.Transition.Face.homEquiv,
  SHIGURE.Transition.Face.homEquiv_apply_val,
  SHIGURE.Transition.Face.homEquiv_symm_apply_app,
  SHIGURE.Transition.Face.project,
  SHIGURE.Transition.Face.project_horizontal,
  SHIGURE.Transition.Face.project_obj_η,
  SHIGURE.Transition.Face.project_map_app,
  SHIGURE.Transition.Face.project_faithful,
  SHIGURE.Transition.Residual.Raw,
  SHIGURE.Transition.Residual.component,
  SHIGURE.Transition.Residual.valid,
  SHIGURE.Transition.Grid.mixed_transport,
  SHIGURE.Transition.Residual.transport,
  SHIGURE.Transition.Grid.UnitExample.unitFace,
  SHIGURE.Transition.Grid.UnitExample.residual,
  SHIGURE.Transition.Grid.UnitExample.residual_unit_contrast
]

end SHIGURE.AxiomAudit.Part4ManyAxes

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ManyAxes
