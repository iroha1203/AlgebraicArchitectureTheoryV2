import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Unit laws on paths with different fixed coefficient images

## Implementation notes

In Theorem 7.7 the strict image of the shared datum depends on the route.
Compare the actual paths after reading each in its native nerve. The functors
to this common target need not be full or injective on objects.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory CategoryTheory.Bicategory

variable {B : Type u} [Category.{v} B]
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{w,z})
  {a b c d : LocallyDiscrete B} {X : Type*} [Category* X]

local notation "act[" f "]" => Cat.Hom.toFunctor (F.map f)
local notation "cell[" m "]" => Cat.Hom.toNatIso m

variable {E : X ⥤ F.obj a}

/-- The comparison of the actual identity stage with the source path. -/
def readUnit {I : X ⥤ F.obj a} (e : I ≅ E ⋙ act[𝟙 a]) : I ≅ E :=
  e ≪≫ Functor.isoWhiskerLeft E (cell[F.mapId a]) ≪≫ Functor.rightUnitor E

/-- Compare two successive stages to the direct image using the native compositor. -/
def readTower (f : a ⟶ b) (g : b ⟶ c)
    {L : X ⥤ F.obj b} {M D : X ⥤ F.obj c}
    (l : L ≅ E ⋙ act[f]) (m : M ≅ L ⋙ act[g]) (r : D ≅ E ⋙ act[f ≫ g]) : M ≅ D :=
  m ≪≫ Functor.isoWhiskerRight l act[g] ≪≫ Functor.associator E act[f] act[g] ≪≫
    Functor.isoWhiskerLeft E (cell[F.mapComp f g]).symm ≪≫ r.symm

variable (f : a ⟶ b) {L M D : X ⥤ F.obj b}

/-- At the source, first removing the identity or collapsing the two stages
gives the same comparison, with the base left unitor retained. -/
theorem readTower_left {I : X ⥤ F.obj a}
    (i : I ≅ E ⋙ act[𝟙 a]) (m : M ≅ I ⋙ act[f]) (r : D ≅ E ⋙ act[𝟙 a ≫ f])
    {u₀ : I ≅ E} (hu : u₀ = readUnit F i) :
    readTower F (𝟙 a) f i m r =
      m ≪≫ Functor.isoWhiskerRight u₀ act[f] ≪≫
        Functor.isoWhiskerLeft E (cell[F.map₂Iso (λ_ f)]).symm ≪≫ r.symm := by
  subst u₀
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [readTower, readUnit, Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatIso_inv,
    Cat.Hom.toNatIso_hom, F.mapComp_id_left_inv, PrelaxFunctor.map₂Iso_inv,
    Cat.Hom.toNatTrans_comp, Cat.whiskerRight_toNatTrans, Cat.leftUnitor_hom_toNatTrans,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app, Functor.map_comp,
    Category.assoc, Category.id_comp]
  erw [(F.map f).toFunctor.map_id]
  rfl

/-- At the target the identity comparison is evaluated on the actual first image. -/
theorem readTower_right (l : L ≅ E ⋙ act[f])
    (m : M ≅ L ⋙ act[𝟙 b]) (r : D ≅ E ⋙ act[f ≫ 𝟙 b]) :
    readTower F f (𝟙 b) l m r =
      readUnit F m ≪≫ l ≪≫ Functor.isoWhiskerLeft E (cell[F.map₂Iso (ρ_ f)]).symm ≪≫ r.symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [readTower, readUnit, Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatIso_inv,
    Cat.Hom.toNatIso_hom, F.mapComp_id_right_inv, PrelaxFunctor.map₂Iso_inv,
    Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans, Cat.rightUnitor_hom_toNatTrans,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.rightUnitor_hom_app, Functor.comp_obj, Category.assoc, Category.id_comp]
  erw [Category.id_comp, Category.id_comp, (F.mapId b).hom.toNatTrans.naturality_assoc (l.hom.app x)]
  rfl

end SHIGURE.SemanticChanges.EvaluatedTransport
