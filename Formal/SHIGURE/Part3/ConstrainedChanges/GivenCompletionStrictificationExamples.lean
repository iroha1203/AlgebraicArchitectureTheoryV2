import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionStrictification
import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramStrictificationExamples

/-! # Admissibility of an original fixed identification -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.EvaluatedDiagramStrictificationExamples

open CategoryTheory CategoryTheory.Limits

/-- Admission tests the original identification, before strictification of
the displayed completion. -/
private def admitsFlip : ObjectProperty (DiagramCompletion inclusion fixedSquare) :=
  fun x => ∃ h : x.fst.of = square,
    fixedIdentification inclusion fixedSquare x =
      eqToIso (congrArg (fun D => inclusion ⋙ D) h) ≪≫ flip

/-- The admitted completions use their full original comparison groupoid. -/
local instance : Groupoid admitsFlip.FullSubcategory := fullSubcategoryGroupoid admitsFlip

/-- The original nonidentity identification is admitted by the rule. -/
private def admittedTwist : admitsFlip.FullSubcategory := ⟨twisted.snd, ⟨rfl, (Iso.refl_trans _).symm⟩⟩

/-- Test evaluation for Construction 8.8. Assigning true throughout the admitted flip subcategory
isolates the effect of requiring the original fixed identification. -/
private def evaluationOfAdmitted : admitsFlip.FullSubcategory ⥤ Discrete Bool :=
  (Functor.const admitsFlip.FullSubcategory).obj (Discrete.mk true)

/-- The original record together with the witness for its positive value. -/
private def acceptedTwist : EvaluatedFiber evaluationOfAdmitted ({true} : Set Bool) :=
  ⟨admittedTwist, Discrete.mk ⟨true, rfl⟩, Iso.refl _⟩

/-- The admitted record read from the strict display has the original flipped identification. -/
theorem admittedFlip_recovered :
    let T := givenCompletionEvaluatedStrictification inclusion fixedSquare admitsFlip.ι
      inclusion_injective evaluationOfAdmitted ({true} : Set Bool)
    let x := T.inverse.obj acceptedTwist
    admitsFlip.ι.obj (T.functor.obj x).fst = twisted.snd := rfl

/-- The underlying square with its identity identification has no admitted
record in the same display. -/
theorem plainExcludedByOriginalIdentification :
    ¬ ∃ x : GivenCompletionStrictDisplay inclusion fixedSquare admitsFlip.ι,
      x.fst.obj = plain.snd := by
  rintro ⟨x, same⟩
  have h := x.fst.property
  change admitsFlip x.fst.obj at h
  rw [same] at h
  rcases h with ⟨model, identification⟩
  have sameModel : model = rfl := Subsingleton.elim _ _
  rw [sameModel, eqToIso_refl, Iso.refl_trans] at identification
  have value := congrArg (fun a : fixedSquare ≅ fixedSquare =>
    a.hom.app WalkingSpan.zero false) identification
  exact (by decide : false ≠ true) value

end SHIGURE.ConstrainedChanges.EvaluatedDiagramStrictificationExamples
