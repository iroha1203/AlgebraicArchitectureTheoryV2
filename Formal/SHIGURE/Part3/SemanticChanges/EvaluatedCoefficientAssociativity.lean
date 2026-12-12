import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedCoefficientUnits

/-! # Associativity for readouts of three actual coefficient stages

## Implementation notes

In Theorem 7.7 the two intermediate direct images are each evaluated
in the same family as the three successive changes. The intermediate
readouts cancel. The remaining equality is exactly the native associator.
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

/-- Theorem 7.7. Compare both pastings at the common target, including
the base associator between the two direct coefficient maps. -/
theorem readTower_assoc (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    {E : X ⥤ F.obj a} {L : X ⥤ F.obj b} {M LM : X ⥤ F.obj c}
    {N MN T D D' : X ⥤ F.obj d}
    (l : L ≅ E ⋙ act[f]) (m : M ≅ L ⋙ act[g]) (n : N ≅ M ⋙ act[h])
    (lm : LM ≅ E ⋙ act[f ≫ g]) (mn : MN ≅ L ⋙ act[g ≫ h])
    (t : T ≅ LM ⋙ act[h])
    (r : D ≅ E ⋙ act[(f ≫ g) ≫ h]) (r' : D' ≅ E ⋙ act[f ≫ (g ≫ h)])
    {p : M ≅ LM} {q : T ≅ D} {s : MN ≅ D'}
    (hp : p = readTower F f g l m lm) (hq : q = readTower F (f ≫ g) h lm t r)
    (hs : s = readTower F f (g ≫ h) l mn r') :
    n ≪≫ Functor.isoWhiskerRight p act[h] ≪≫
        t.symm ≪≫ q =
      readTower F g h m n mn ≪≫ s ≪≫
        r' ≪≫ Functor.isoWhiskerLeft E (cell[F.map₂Iso (α_ f g h)]).symm ≪≫ r.symm := by
  subst p q s
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [readTower, Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatIso_inv,
    PrelaxFunctor.map₂Iso_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.comp_obj, Functor.map_comp, Category.assoc,
    Category.id_comp, Iso.inv_hom_id_app_assoc]
  erw [Iso.map_inv_hom_id_assoc (lm.app x) act[h]]
  have assoc := congrArg (fun η => η.toNatTrans.app (E.obj x))
    (F.mapComp_assoc_left_inv f g h)
  simp only [Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans,
    Cat.whiskerRight_toNatTrans, Cat.associator_hom_toNatTrans,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app] at assoc
  erw [← Category.assoc _ _ (r.inv.app x), assoc, Category.id_comp, Category.assoc, Category.assoc,
    (F.mapComp g h).inv.toNatTrans.naturality_assoc (l.hom.app x)]

end SHIGURE.SemanticChanges.EvaluatedTransport
