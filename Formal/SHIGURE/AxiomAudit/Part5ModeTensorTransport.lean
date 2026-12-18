import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.ModeDomain
import Formal.SHIGURE.Part5.Transport.ModeDomainComposition
import Formal.SHIGURE.Part5.Transport.ModeDomainInputs
import Formal.SHIGURE.Part5.Transport.ModeDomainRow
import Formal.SHIGURE.Part5.Transport.ModeDomainTheory
import Formal.SHIGURE.Part5.Transport.ModeDomainWriting
import Formal.SHIGURE.Part5.Transport.ModeFixedDomain
import Formal.SHIGURE.Part5.Transport.ModeFixedTensor
import Formal.SHIGURE.Part5.Transport.ModePermissionTest
import Formal.SHIGURE.Part5.Transport.ModePositiveTest
import Formal.SHIGURE.Part5.Transport.ModeSupportTest
import Formal.SHIGURE.Part5.Transport.ModeTensor
import Formal.SHIGURE.Part5.Transport.ModeTensorRow
import Formal.SHIGURE.Part5.Transport.ModeTensorSupport
import Formal.SHIGURE.Part5.Transport.ModeTensorTheory
import Formal.SHIGURE.Part5.Transport.ModeTensorWriting

/-! # 第14章 §14.2　テンソルの宣言支持と輸送の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ModeTensorTransport

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Exact.DomainTest.ofNames,
  SHIGURE.Transport.Exact.DomainTest.inputs_tuple,
  SHIGURE.Transport.Exact.DomainTest.read_restrict,
  SHIGURE.Transport.Exact.DomainTest.square,
  SHIGURE.Transport.Exact.DomainTest.identity,
  SHIGURE.Transport.Exact.DomainTest.composition,
  SHIGURE.Transport.Exact.DomainTest.inputs_id,
  SHIGURE.Transport.Exact.DomainTest.input,
  SHIGURE.Transport.Exact.DomainTest.inputs_comp,
  SHIGURE.Transport.Exact.DomainTest.models,
  SHIGURE.Transport.Exact.DomainTest.row,
  SHIGURE.Transport.Exact.DomainTest.transport,
  SHIGURE.Transport.Exact.DomainTest.laws,
  SHIGURE.Transport.Exact.DomainTest.total,
  SHIGURE.Transport.Exact.DomainTest.pull_id,
  SHIGURE.Transport.Exact.DomainTest.pull_comp,
  SHIGURE.Transport.Exact.DomainTest.valid,
  SHIGURE.Transport.Exact.DomainTest.pull,
  SHIGURE.Transport.Exact.DomainTest.core,
  SHIGURE.Transport.Exact.DomainTest.coreNames,
  SHIGURE.Transport.Exact.DomainTest.underlying,
  SHIGURE.Transport.Exact.DomainTest.PresentationData,
  SHIGURE.Transport.Exact.DomainTest.exact_support,
  SHIGURE.Transport.Exact.DomainTest.interpretationOf,
  SHIGURE.Transport.Exact.DomainTest.tensor_laws,
  SHIGURE.Transport.Exact.DomainTest.carriers,
  SHIGURE.Transport.Exact.DomainTest.coefficients,
  SHIGURE.Transport.Exact.DomainTest.fixedTransport,
  SHIGURE.Transport.Exact.DomainTest.coordinates,
  SHIGURE.Transport.Exact.TensorTest.carriers,
  SHIGURE.Transport.Exact.TensorTest.coefficients,
  SHIGURE.Transport.Exact.TensorTest.fixedTransport,
  SHIGURE.Transport.Exact.TensorTest.coordinates,
  SHIGURE.Transport.Exact.Integer.pair,
  SHIGURE.Transport.Exact.Integer.fails,
  SHIGURE.Transport.Exact.Integer.selected,
  SHIGURE.Transport.Exact.Integer.allowed,
  SHIGURE.Transport.Exact.Integer.asymmetric,
  SHIGURE.Transport.Exact.Integer.denied,
  SHIGURE.Transport.Exact.Integer.diagram,
  SHIGURE.Transport.Exact.Integer.marked,
  SHIGURE.Transport.Exact.Integer.markedBook,
  SHIGURE.Transport.Exact.Integer.marked_preserves,
  SHIGURE.Transport.Exact.Integer.book,
  SHIGURE.Transport.Exact.Integer.accepts,
  SHIGURE.Transport.Exact.Integer.impossible,
  SHIGURE.Transport.Exact.Integer.rejects,
  SHIGURE.Transport.Exact.Integer.falseWriting,
  SHIGURE.Transport.Exact.Integer.falseBase,
  SHIGURE.Transport.Exact.Integer.rejects_false,
  SHIGURE.Transport.Exact.Integer.listed,
  SHIGURE.Transport.Exact.Integer.names,
  SHIGURE.Transport.Exact.Integer.additional,
  SHIGURE.Transport.Exact.Integer.simultaneous,
  SHIGURE.Transport.Exact.Integer.accepts_true,
  SHIGURE.Transport.Exact.Integer.twice,
  SHIGURE.Transport.Exact.Integer.duplicate,
  SHIGURE.Transport.Exact.Integer.swapNames,
  SHIGURE.Transport.Exact.Integer.swap_written,
  SHIGURE.Transport.Exact.Integer.only_first,
  SHIGURE.Transport.Exact.Integer.support_test,
  SHIGURE.Transport.Exact.TensorTest.native_restrict,
  SHIGURE.Transport.Exact.TensorTest.square,
  SHIGURE.Transport.Exact.TensorTest.permitted,
  SHIGURE.Transport.Exact.TensorTest.tensorModels,
  SHIGURE.Transport.Exact.TensorTest.valid,
  SHIGURE.Transport.Exact.TensorTest.compare_read,
  SHIGURE.Transport.Exact.TensorTest.pull,
  SHIGURE.Transport.Exact.TensorTest.models,
  SHIGURE.Transport.Exact.TensorTest.row,
  SHIGURE.Transport.Exact.TensorTest.transport,
  SHIGURE.Transport.Exact.TensorTest.laws,
  SHIGURE.Transport.Exact.TensorTest.Entry,
  SHIGURE.Transport.Exact.TensorTest.Entry.move,
  SHIGURE.Transport.Exact.TensorTest.Entry.move_id,
  SHIGURE.Transport.Exact.TensorTest.Book,
  SHIGURE.Transport.Exact.TensorTest.Book.entry,
  SHIGURE.Transport.Exact.TensorTest.Book.support,
  SHIGURE.Transport.Exact.TensorTest.Book.Preserves,
  SHIGURE.Transport.Exact.TensorTest.Book.preserves_id,
  SHIGURE.Transport.Exact.TensorTest.names_comp,
  SHIGURE.Transport.Exact.TensorTest.same,
  SHIGURE.Transport.Exact.TensorTest.Equations,
  SHIGURE.Transport.Exact.TensorTest.Equations.presentation,
  SHIGURE.Transport.Exact.TensorTest.Permitted,
  SHIGURE.Transport.Exact.TensorTest.named,
  SHIGURE.Transport.Exact.TensorTest.theories,
  SHIGURE.Transport.Exact.TensorTest.Writing,
  SHIGURE.Transport.Exact.TensorTest.Writing.derives,
  SHIGURE.Transport.Exact.TensorTest.Writing.equiv,
  SHIGURE.Transport.Exact.TensorTest.Writing.support_iff,
  SHIGURE.Transport.Exact.TensorTest.PresentationData,
  SHIGURE.Transport.Exact.TensorTest.exact_support
]

end SHIGURE.AxiomAudit.Part5ModeTensorTransport

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ModeTensorTransport
