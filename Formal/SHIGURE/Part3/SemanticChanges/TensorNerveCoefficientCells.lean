import Formal.SHIGURE.Part3.SemanticChanges.TotalModificationTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport

/-! # Theorem 7.7. The native total pseudofunctor uses the original coefficient cells

## Implementation notes

Read the Grothendieck comparisons before specializing to tensor models.
The total pseudofunctor packages the identity and composition equalities
as transports in Cat. The component formula uses the original row maps.
-/

universe u v j h t w

noncomputable section

namespace SHIGURE.SemanticChanges.CoefficientTheoryFamily

open CategoryTheory SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type u} [Category.{v} B] {J : Type j} [Category.{h} J]
  (F : CoefficientTheoryFamily.{u,j,v,h,w,t} B J) (R : B)

/-- The native unit at every model is the one obtained from the row modification. -/
theorem nativeTotalUnit_eq :
    Cat.Hom.toNatIso ((totalCoefficientFamily F).mapId ⟨R⟩) =
      TotalModificationTransport.mapModificationIso (F.mapId ⟨R⟩) ≪≫
        Pseudofunctor.CoGrothendieck.mapIdIso (F.obj ⟨R⟩) := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  simp only [Cat.Hom.toNatIso_hom, totalCoefficientFamily, Pseudofunctor.comp_mapId,
    Iso.trans_hom, Cat.Hom₂.comp_app, totalLift, eqToIso.hom, Cat.eqToHom_app,
    NatTrans.comp_app, Pseudofunctor.CoGrothendieck.mapIdIso, NatIso.ofComponents_hom_app]
  rfl

/-- Two changes compare by the actual total coefficient compositor. -/
theorem nativeTotalTower_eq {S T : B} (b : R ⟶ S) (c : S ⟶ T) :
    (Cat.Hom.toNatIso ((totalCoefficientFamily F).mapComp b.toLoc c.toLoc)).symm =
      (Pseudofunctor.CoGrothendieck.mapCompIso (F.map b.toLoc) (F.map c.toLoc)).symm ≪≫
        TotalModificationTransport.mapModificationIso (F.mapComp b.toLoc c.toLoc).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  simp only [Iso.symm_hom, Cat.Hom.toNatIso_inv, totalCoefficientFamily,
    Pseudofunctor.comp_mapComp, Iso.trans_inv, Cat.Hom₂.comp_app, totalLift,
    eqToIso.inv, Cat.eqToHom_app, Iso.trans_hom, NatTrans.comp_app,
    Pseudofunctor.CoGrothendieck.mapCompIso, NatIso.ofComponents_inv_app]
  rfl

end SHIGURE.SemanticChanges.CoefficientTheoryFamily
