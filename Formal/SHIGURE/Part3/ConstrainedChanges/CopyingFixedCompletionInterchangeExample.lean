import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingFixedCompletionOriginalExample
import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedContextTransport

/-! # The original coefficient and context comparison of fixed Copying completions -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
open CategoryTheory CategoryTheory.Limits SemanticChanges
open PrimitiveDiagramCoefficientContextExamples

/-- Specialize the interchange of Theorem 8.12, step 5, to reduction modulo two and the Boolean
context inclusion at the sole theory. -/
private def originalFixedCopyingInterchange :=
  Cat.Hom.toNatIso (CoefficientTheoryFamily.modificationAt
    (NativeDecoratedTransport.copyingContextScalarModification CopyingSchemeCompletionFixture.choices
      CopyingSchemeCompletionFixture.restricted_le_retained reduction.op)
    (Discrete.mk ()))

universe c hc b hb a ha

/-- For Theorem 8.12, step 5, whisker a natural isomorphism of meaning functors with the given
readout of fully fixed parallel pairs. -/
private def fixedInterchangeRecords
    {C : Type c} [Category.{hc} C]
    {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
    (d : WalkingParallelPair ⥤ A) (R : C ⥤ DiagramCompletion (𝟭 WalkingParallelPair) d)
    {L M : A ⥤ B} (chi : L ≅ M) :=
  Functor.isoWhiskerLeft R (diagramCompletionPostcomposeIso (𝟭 WalkingParallelPair) d chi)

set_option cleanup.letToHave false in
/-- Lift the actual nonflat coefficient/context χ at the chosen fixed theory
to every original primitive completion, including its specified identification. -/
def fixedCopyingOriginalContextChi :=
  fixedInterchangeRecords fixedDiagram originalReadout originalFixedCopyingInterchange

end SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
end
