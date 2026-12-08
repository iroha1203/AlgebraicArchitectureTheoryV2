import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingIsoHomTransportFunctorEquality
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Original equality comparisons transport through the actual change nerve -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalCellReadout

open CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Applying the actual nerve comparison to a whole equality preserves that equality. -/
theorem changeNerveMapIso_eqToIso {F G : C ⥤ D} (p : F = G) (n : ℕ) :
    changeNerveMapIso (eqToIso p) n = eqToIso (congrArg (fun L => changeNerveMap L n) p) := by
  subst G
  apply Iso.ext
  apply NatTrans.ext
  funext X
  change (changeNerveMapIso (Iso.refl F) n).hom.app X = 𝟙 _
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change (((changeNerveMapIso (Iso.refl F) n).hom.app X).iso.app i).hom = 𝟙 _
  exact changeNerveMapIso_component (Iso.refl F) n X i

/-- The comparison on original chains inherits equality transport from its native cell. -/
theorem changeNerveMapIso_transport {F G : C ⥤ D} {e : F ≅ G}
    (transport : isoHomTransport e) (n : ℕ) : isoHomTransport (changeNerveMapIso e n) := by
  obtain ⟨p, he⟩ := isoHomTransport_exists_eqToIso transport
  rw [he, changeNerveMapIso_eqToIso]
  exact isoHomTransport_eqToIso _

/-- The original composable-arrows map compositor uses equality transport. -/
theorem changeNerveMapComp_transport (F : C ⥤ D) (G : D ⥤ E) (n : ℕ) :
    isoHomTransport (changeNerveMapComp F G n) := fun _ => ⟨rfl, rfl⟩

/-- The original composable-arrows identity comparison uses equality transport. -/
theorem changeNerveMapId_transport (C : Type*) [Category* C] (n : ℕ) :
    isoHomTransport (changeNerveMapId C n) := fun _ => ⟨rfl, rfl⟩

end SHIGURE.SemanticChanges.NativeCopyingTotalCellReadout
