import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDiagramFamilyModeExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalCompletionRecordSelector

/-! # Original fixed alpha with two selector witnesses -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDiagramWitnessExample
open CategoryTheory CategoryTheory.Limits SemanticChanges
open EvaluatedDiagramStrictificationExamples
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Distinct selector witnesses both request the same original value. -/
private def originalSelector : Discrete Bool ⥤ Discrete Int :=
  (Functor.const (Discrete Bool)).obj (Discrete.mk 1)

/-- Use the already admitted original Set completion as the positive record for both selectors. -/
private def originalPositive :
    CategoricalPullback (evaluation 1) originalSelector :=
  ⟨(collapseExpandedDiagramRecords inclusion fixed records).obj positive, Discrete.mk true,
    eqToIso (congrArg Discrete.mk (positive_value 1))⟩

/-- The exact completion strictification preserves the actual admitted
record and the selected witness from the same original positive alpha. -/
theorem givenOriginalNativeSelector_recovered :
    let e := givenCompletionSelectorStrictification inclusion fixed
      (originalDiagramRecordCompletionReader inclusion fixed records)
      inclusion_injective (evaluation 1) originalSelector
    let x := e.inverse.obj originalPositive
    x.fst.fst = originalPositive.fst ∧ x.snd = Discrete.mk true :=
  ⟨rfl, rfl⟩

/-- The same native diagram and original record, with only its fixed alpha
changed, are excluded with either of the two original selector witnesses. -/
theorem givenOriginalNativeSelector_rejects_negative :
    ¬ ∃ x : CategoricalPullback (evaluation 1) originalSelector,
      x.fst = (collapseExpandedDiagramRecords inclusion fixed records).obj negative := by
  rintro ⟨x, same⟩
  have value := Discrete.eq_of_hom x.iso.hom
  change ((evaluation 1).obj x.fst).as = 1 at value
  rw [same] at value
  exact (by decide : (-1 : Int) ≠ 1) ((negative_value 1).symm.trans value)

/-- The actual Set coefficient arrow transports the original positive
completion and retains its positive selector witness. -/
theorem givenOriginalNativeSelector_coefficient
    {R S : CommAlgCat.{0} Int} (b : R ⟶ S) :
    let H := ((nativeSetDiagramMeaning Int NativeExamples.theory).map b.toLoc).toFunctor
    let reader := originalDiagramRecordCompletionReader inclusion fixed records
    let e := givenCompletionSelectorStrictification inclusion fixed reader
      inclusion_injective (evaluation 1) originalSelector
    let t := givenCompletionSelectorTransport inclusion fixed reader
      inclusion_injective (evaluation 1) originalSelector H
    let y := t.functor.obj (e.inverse.obj originalPositive)
    y.fst.fst = originalPositive.fst ∧ y.snd = Discrete.mk true :=
  ⟨rfl, rfl⟩

end SHIGURE.ConstrainedChanges.NativeDiagramWitnessExample
end
