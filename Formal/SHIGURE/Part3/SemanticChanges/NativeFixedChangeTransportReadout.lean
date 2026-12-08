import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTransport

/-! # Evaluation of transport on the entire fixed change groupoid -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

section
variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
variable (p : C ⥤ D) (q : C' ⥤ D') (L : C ⥤ C') (M : D ⥤ D')
  (square : p ⋙ M = L ⋙ q) (data : D)

/-- Transport and ambient inclusion give the same original functor. -/
private theorem transport_forget :
    transport p q L M square data ⋙
      Functor.Fiber.fiberInclusion (p := q) (S := M.obj data) =
    Functor.Fiber.fiberInclusion (p := p) (S := data) ⋙ L := by
  refine Functor.hext (fun _ => rfl) ?_
  intro A B f
  rfl

/-- Reading every transported change and comparison in the ambient category
recovers the original functor on both endpoints and the whole arrow. -/
def transportChanges_forget :
    mapChanges (transport p q L M square data) ⋙
      mapChanges (Functor.Fiber.fiberInclusion (p := q) (S := M.obj data)) ≅
    mapChanges (Functor.Fiber.fiberInclusion (p := p) (S := data)) ⋙ mapChanges L :=
  (mapChangesComp _ _).symm ≪≫
    eqToIso (congrArg (fun F => mapChanges F) (transport_forget p q L M square data)) ≪≫
    mapChangesComp _ _

end

end SHIGURE.SemanticChanges.NativeFixedReduct
