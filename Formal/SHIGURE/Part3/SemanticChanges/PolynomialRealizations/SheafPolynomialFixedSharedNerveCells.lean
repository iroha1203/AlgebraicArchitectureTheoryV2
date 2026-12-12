import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Coherent coefficient actions on each actual rooted polynomial nerve degree -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory Opposite SemanticChanges

/-- The identity cell in the nerve family uses the original unit at every vertex.
API for changeNerveFamily in Theorem 7.7. The input is the coefficient
pseudofunctor of Construction 7.4 before passage to chains. -/
theorem nerveFamily_unit {B : Type*} [Category* B]
    (F : Pseudofunctor (LocallyDiscrete B) Cat) (b : B) (n : ℕ) :
    Cat.Hom.toNatIso ((changeNerveFamily F n).mapId ⟨b⟩) =
      changeNerveMapIso (Cat.Hom.toNatIso (F.mapId ⟨b⟩)) n := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The forward tower of the nerve family is the action of the original
forward coefficient compositor on complete diagrams.
API for changeNerveFamily in Theorem 7.7. The input is the coefficient
pseudofunctor of Construction 7.4 before passage to chains. -/
theorem nerveFamily_tower {B : Type*} [Category* B]
    (F : Pseudofunctor (LocallyDiscrete B) Cat) {b c e : B}
    (f : b ⟶ c) (g : c ⟶ e) (n : ℕ) :
    (Cat.Hom.toNatIso ((changeNerveFamily F n).mapComp f.toLoc g.toLoc)).symm =
      changeNerveMapIso (Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).symm n := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

end SHIGURE.PolynomialRealizations.FixedShared
