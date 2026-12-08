import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-! # The comparison for a cover refinement uses the actual composition component -/

universe u v w

noncomputable section

namespace SHIGURE.SchemeDescent
open CategoryTheory CategoryTheory.Pseudofunctor Opposite

variable {C : Type u} [Category C]
  (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v,w})
  {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y)
  (A : P.obj (.mk (op X)))

/-- Eliminate the actual identity-base pullback in the refinement square.
Its remaining component is exactly the pseudofunctor composition map. -/
theorem refinementComparisonComponent_hom :
    (P.map (g ≫ f).op.toLoc).toFunctor.map ((Cat.Hom.toNatIso (P.mapId (.mk (op X)))).inv.app A) ≫
      (Cat.Hom.toNatIso (P.isoMapOfCommSq
        (CommSq.mk (show g ≫ f = (g ≫ f) ≫ 𝟙 X from (Category.comp_id _).symm)).op.toLoc)).hom.app A =
      (Cat.Hom.toNatIso (P.mapComp f.op.toLoc g.op.toLoc)).hom.app A := by
  let q : LocallyDiscrete.mk (op X) ⟶ LocallyDiscrete.mk (op Z) := (g ≫ f).op.toLoc
  have unit : 𝟙 (LocallyDiscrete.mk (op X)) ≫ q = q := Category.id_comp q
  have composition : f.op.toLoc ≫ g.op.toLoc = q := rfl
  rw [P.isoMapOfCommSq_eq _ q (by exact unit)]
  change (P.map q).toFunctor.map ((Cat.Hom.toNatIso (P.mapId (.mk (op X)))).inv.app A) ≫
      (Cat.Hom.toNatIso
        ((P.mapComp' (𝟙 (LocallyDiscrete.mk (op X))) q q unit).symm ≪≫
          P.mapComp' f.op.toLoc g.op.toLoc q composition)).hom.app A = _
  have compComparison :
      P.mapComp' f.op.toLoc g.op.toLoc q composition = P.mapComp f.op.toLoc g.op.toLoc :=
    P.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc
  rw [compComparison]
  have unitComparison :
      (P.mapComp' (𝟙 (LocallyDiscrete.mk (op X))) q q unit).inv.toNatTrans.app A =
        (P.map q).toFunctor.map ((Cat.Hom.toNatIso (P.mapId (.mk (op X)))).hom.app A) := by
    have component := congrArg (fun k => k.toNatTrans.app A) (P.mapComp'_id_comp_inv q)
    change _ = (P.map q).toFunctor.map ((Cat.Hom.toNatIso (P.mapId (.mk (op X)))).hom.app A) ≫ 𝟙 _ at component
    exact component.trans (Category.comp_id _)
  change (P.map q).toFunctor.map ((Cat.Hom.toNatIso (P.mapId (.mk (op X)))).inv.app A) ≫
      ((P.mapComp' (𝟙 (LocallyDiscrete.mk (op X))) q q unit).inv.toNatTrans.app A ≫
        (Cat.Hom.toNatIso (P.mapComp f.op.toLoc g.op.toLoc)).hom.app A) = _
  rw [unitComparison, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app]
  let comparison := (Cat.Hom.toNatIso (P.mapComp f.op.toLoc g.op.toLoc)).hom.app A
  change (P.map q).toFunctor.map (𝟙 A) ≫ comparison = comparison
  exact (congrArg (fun h => h ≫ comparison) ((P.map q).toFunctor.map_id A)).trans
    (Category.id_comp comparison)

end SHIGURE.SchemeDescent
