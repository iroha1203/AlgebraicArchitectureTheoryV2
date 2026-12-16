import Formal.SHIGURE.Part4.DoubleDescent.GridLawsDetection
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportWitness

/-! # Two existential Laws on the same double family of sheaves -/

noncomputable section
namespace SHIGURE.SheafGrid.LawExample
open AlgebraicGeometry CategoryTheory SheafSupport.Example SheafBridge
variable {S : Scheme.{0}} (C : Scheme.OpenCover.{0} S) (K : DeclarationCover support)

/-- The sole sort of the existence test occurs in a member of any cover. -/
private theorem together (p : Formula (DeclarationContext.Selected.signature support) [sharedSort]) :
    SupportCover.Together K (fun _ : Unit => (witness p).refs) := by
  intro _
  obtain ⟨i,hi⟩ := K.covers (retained (P := Chapter3.OmittedLaw.presentation) (.sort ()))
  exact ⟨i, Set.singleton_subset_iff.mpr hi⟩

/-- The same grid allows a witness for truth and precludes one for falsehood.
Neither cover must have a chosen nonempty member. -/
theorem contrast [Nonempty S] :
    let X := (coeffStage C K).restrict.obj (realize (sample S))
    localLaws C K (fun _ : Unit => witness .truth) X ∧
    ¬ localLaws C K (fun _ : Unit => witness .falsehood) X :=
  ⟨(laws_iff C K _ (together K .truth) _).mp (written_contrast S).1,
    fun h => (written_contrast S).2 ((laws_iff C K _ (together K .falsehood) _).mpr h)⟩

end SHIGURE.SheafGrid.LawExample
