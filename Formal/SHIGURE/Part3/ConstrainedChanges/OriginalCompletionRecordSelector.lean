import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramStrictification

/-! # The original record with its original fixed identification -/

universe j hj k hk a ha c hc
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ Core (J ⥤ A))

/-- Read the same original diagram, its actual fixed identification, and
the complete comparisons satisfying their original fixed square. -/
def originalDiagramRecordCompletionReader :
    OriginalDiagramRecordFiber ι fixed records ⥤ DiagramCompletion ι fixed where
  obj x := ⟨records.obj x.fst, x.snd, x.iso⟩
  map f := ⟨records.map f.fst, f.snd, f.w⟩
  map_id x := CategoricalPullback.hom_ext (records.map_id x.fst) rfl
  map_comp f g := CategoricalPullback.hom_ext (records.map_comp f.fst g.fst) rfl

/-- The original fixed identification is the fixed identification of the
actual completion used for this strict display. -/
theorem originalDiagramRecordCompletionReader_identification
    (x : OriginalDiagramRecordFiber ι fixed records) :
    ((originalDiagramRecordCompletionReader ι fixed records).obj x).iso = x.iso :=
  rfl

/-- The full original admitted record, including its original alpha, occurs
as the first component of the strict display. -/
abbrev OriginalDiagramGivenStrictDisplay :=
  GivenCompletionStrictDisplay ι fixed (originalDiagramRecordCompletionReader ι fixed records)

/-- The fixed identification in the record precedes strictification. This
equivalence supplies the original endpoint fiber to the selector pullback. -/
def originalDiagramGivenStrictification (hinj : Function.Injective ι.obj) :
    OriginalDiagramGivenStrictDisplay ι fixed records ≌
      OriginalDiagramRecordFiber ι fixed records :=
  givenCompletionStrictification ι fixed
    (originalDiagramRecordCompletionReader ι fixed records) hinj

end SHIGURE.ConstrainedChanges
end
