import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.CoordinateChart
import Formal.SHIGURE.Part5.Transport.CoordinateCopying
import Formal.SHIGURE.Part5.Transport.CoordinateDomain
import Formal.SHIGURE.Part5.Transport.CoordinateExample
import Formal.SHIGURE.Part5.Transport.CoordinatePolynomial
import Formal.SHIGURE.Part5.Transport.CoordinateTensor
import Formal.SHIGURE.Part5.Transport.CoordinateTransport

/-! # 第14章 §14.2　担体の座標選択の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Coordinates

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Exact.Chart,
  SHIGURE.Transport.Exact.Chart.identity,
  SHIGURE.Transport.Exact.Row.Changes,
  SHIGURE.Transport.Exact.Row.comparison,
  SHIGURE.Transport.Exact.Row.equivalence,
  SHIGURE.Transport.Exact.CopyingTest.change,
  SHIGURE.Transport.Exact.CopyingTest.changeIso,
  SHIGURE.Transport.Exact.CopyingTest.change_split,
  SHIGURE.Transport.Exact.CopyingTest.model,
  SHIGURE.Transport.Exact.CopyingTest.modelIso,
  SHIGURE.Transport.Exact.CopyingTest.move,
  SHIGURE.Transport.Exact.CopyingTest.choices,
  SHIGURE.Transport.Exact.DomainTest.inputs,
  SHIGURE.Transport.Exact.DomainTest.change,
  SHIGURE.Transport.Exact.DomainTest.domain_image,
  SHIGURE.Transport.Exact.DomainTest.forward,
  SHIGURE.Transport.Exact.DomainTest.backward,
  SHIGURE.Transport.Exact.DomainTest.changeIso,
  SHIGURE.Transport.Exact.DomainTest.move,
  SHIGURE.Transport.Exact.DomainTest.choices,
  SHIGURE.Transport.Exact.Integer.negate,
  SHIGURE.Transport.Exact.Integer.flip,
  SHIGURE.Transport.Exact.Integer.forbidden,
  SHIGURE.Transport.Exact.Integer.D,
  SHIGURE.Transport.Exact.Integer.moved,
  SHIGURE.Transport.Exact.Integer.changed,
  SHIGURE.Transport.Exact.PolynomialTest.move,
  SHIGURE.Transport.Exact.PolynomialTest.move_hom_onSort,
  SHIGURE.Transport.Exact.PolynomialTest.move_rank,
  SHIGURE.Transport.Exact.PolynomialTest.move_laws,
  SHIGURE.Transport.Exact.PolynomialTest.choices,
  SHIGURE.Transport.Exact.TensorTest.change,
  SHIGURE.Transport.Exact.TensorTest.forward,
  SHIGURE.Transport.Exact.TensorTest.changeIso,
  SHIGURE.Transport.Exact.TensorTest.model,
  SHIGURE.Transport.Exact.TensorTest.modelIso,
  SHIGURE.Transport.Exact.TensorTest.move,
  SHIGURE.Transport.Exact.TensorTest.choices,
  SHIGURE.Transport.Exact.Row.renamed,
  SHIGURE.Transport.Exact.Row.compare_unit,
  SHIGURE.Transport.Exact.Row.compare_counit,
  SHIGURE.Transport.Exact.Row.chosen_bijective
]

end SHIGURE.AxiomAudit.Part5Coordinates

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Coordinates
