import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeData
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeEdge
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeExample
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeMixed
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubePaste
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeRead
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeResidual

/-! # Kernel audit for three restriction directions in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4ExchangeCube

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transition.Cube,
  SHIGURE.Transition.Cube.edge,
  SHIGURE.Transition.Grid.Example.diagonalCube,
  SHIGURE.Transition.Grid.Example.horizontalEdge,
  SHIGURE.Transition.Grid.Example.verticalEdge,
  SHIGURE.Transition.Grid.Example.cube_contrast,
  SHIGURE.Transition.Grid.Example.no_marked_cube,
  SHIGURE.Transition.Cube.mixed_iff,
  SHIGURE.Transition.Change.paste_iff,
  SHIGURE.Transition.Grid.underlyingChange,
  SHIGURE.Transition.Grid.read_move,
  SHIGURE.Transition.Face.read_mixed
]

end SHIGURE.AxiomAudit.Part4ExchangeCube

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ExchangeCube
