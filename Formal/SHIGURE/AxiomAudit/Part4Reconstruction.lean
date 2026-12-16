import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionDiagonal
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionExample
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionFaces
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionFixed
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionLift
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionNatural
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionOrders
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionStage
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionXi

/-! # Kernel audit for the reconstruction comparison in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4Reconstruction

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transition.Grid.UnitExample.insert,
  SHIGURE.Transition.Grid.UnitExample.insert_equiv,
  SHIGURE.Transition.Grid.UnitExample.face,
  SHIGURE.Transition.Grid.UnitExample.square,
  SHIGURE.Transition.Grid.UnitExample.transport,
  SHIGURE.Transition.Grid.UnitExample.stage,
  SHIGURE.Transition.Grid.UnitExample.faces,
  SHIGURE.Transition.Grid.UnitExample.preserve_exchange,
  SHIGURE.Transition.Grid.UnitExample.reject_exchange,
  SHIGURE.Reconstruction.Example.marked,
  SHIGURE.Reconstruction.Example.recover,
  SHIGURE.Reconstruction.Example.contrast,
  SHIGURE.Transition.Grid.localFamily,
  SHIGURE.Transition.Grid.localFaithful,
  SHIGURE.Transition.Grid.identify,
  SHIGURE.Transition.Grid.identify_hom,
  SHIGURE.Transition.Grid.align,
  SHIGURE.Reconstruction.Lift.trivialization,
  SHIGURE.Reconstruction.Lift.map_trivialization_hom,
  SHIGURE.Reconstruction.Lift.trivialization_unique,
  SHIGURE.Reconstruction.Lift.descend_trivialization_iff,
  SHIGURE.Reconstruction.Lift,
  SHIGURE.Reconstruction.choose,
  SHIGURE.Reconstruction.change,
  SHIGURE.Reconstruction.change_hom,
  SHIGURE.Reconstruction.Lift.descend,
  SHIGURE.Reconstruction.Lift.formula,
  SHIGURE.Reconstruction.Lift.comm,
  SHIGURE.Reconstruction.Lift.unique,
  SHIGURE.Reconstruction.functor,
  SHIGURE.Reconstruction.comparison,
  SHIGURE.Reconstruction.comparison_formula,
  SHIGURE.Reconstruction.comparison_unique,
  SHIGURE.Reconstruction.comparison_fixed,
  SHIGURE.Reconstruction.comparison_trans,
  SHIGURE.Transition.Grid.other,
  SHIGURE.Transition.Grid.reversed,
  SHIGURE.Transition.Grid.Faces,
  SHIGURE.Transition.Grid.Faces.recover,
  SHIGURE.Transition.Grid.Faces.recover_app,
  SHIGURE.Transition.Grid.Faces.xi,
  SHIGURE.Transition.Grid.Faces.unique,
  SHIGURE.Transition.Grid.Faces.fixed,
  SHIGURE.Transition.Grid.readFunctor,
  SHIGURE.Transition.Grid.Stage,
  SHIGURE.Transition.Grid.Stage.refineCharts,
  SHIGURE.Transition.Grid.Stage.refineCharts_isEquivalence,
  SHIGURE.Transition.Grid.Stage.restrict,
  SHIGURE.Transition.Grid.Stage.restrict_isEquivalence,
  SHIGURE.Transition.Grid.Stage.recover,
  SHIGURE.Reconstruction.Lift.xi,
  SHIGURE.Reconstruction.Lift.xi_hom,
  SHIGURE.Reconstruction.Lift.xi_inv,
  SHIGURE.Reconstruction.Lift.xi_formula,
  SHIGURE.Reconstruction.Lift.xi_comm,
  SHIGURE.Reconstruction.Lift.xi_unique,
  SHIGURE.Reconstruction.Lift.existsUnique_xi,
  SHIGURE.Reconstruction.Lift.xi_naturality,
  SHIGURE.Reconstruction.Lift.xi_trans
]

end SHIGURE.AxiomAudit.Part4Reconstruction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Reconstruction
