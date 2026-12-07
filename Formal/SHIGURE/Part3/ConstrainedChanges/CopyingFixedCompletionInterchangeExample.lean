import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingFixedCompletionOriginalExample
import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedContextTransport

/-! # The original coefficient and context comparison of fixed Copying completions -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
open CategoryTheory CategoryTheory.Limits SemanticChanges
open PrimitiveDiagramCoefficientContextExamples

private def originalFixedCopyingInterchange :=
  Cat.Hom.toNatIso (CoefficientTheoryFamily.modificationAt
    (NativeDecoratedTransport.copyingContextScalarModification CopyingSchemeCompletionFixture.choices
      CopyingSchemeCompletionFixture.restricted_le_retained reduction.op)
    (Discrete.mk ()))

universe c hc b hb a ha

private def fixedInterchangeRecords
    {C : Type c} [Category.{hc} C]
    {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
    (d : WalkingParallelPair ⥤ A) (R : C ⥤ DiagramCompletion (𝟭 WalkingParallelPair) d)
    {L M : A ⥤ B} (chi : L ≅ M) :=
  Functor.isoWhiskerLeft R (diagramCompletionPostcomposeIso (𝟭 WalkingParallelPair) d chi)

private theorem fixedInterchangeVertex
    {C : Type c} [Category.{hc} C]
    {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
    (d : WalkingParallelPair ⥤ A) (R : C ⥤ DiagramCompletion (𝟭 WalkingParallelPair) d)
    {L M : A ⥤ B} (chi : L ≅ M) (x : C) (v : WalkingParallelPair) :
    ((fixedInterchangeRecords d R chi).hom.app x).fst.iso.hom.app v = chi.hom.app ((R.obj x).fst.of.obj v) := rfl

set_option cleanup.letToHave false in
/-- Lift the actual nonflat coefficient/context χ at the chosen fixed theory
to every original primitive completion, including its specified identification. -/
def fixedCopyingOriginalContextChi :=
  fixedInterchangeRecords fixedDiagram originalReadout originalFixedCopyingInterchange

end SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
end
