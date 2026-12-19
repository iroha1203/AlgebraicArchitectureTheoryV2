import Formal.SHIGURE.Part5.Transport.CompleteRoutes

/-!
# 系14.10a　端点と固定同定に対する二経路の一致

## Implementation notes

元の端点比較を目標側の往復と係数交換同型で挟んだ自然同型に対し、
元の記録への往復を自然性の引数とする。これで固定対象上に残る比較も決まる。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v i k w u' v' i' k' w' s t a b s' t' a' b' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Reindex
variable {X : Stage.{u,v,i,k,w}} {Y : Stage.{u',v',i',k',w'}}
    {C : Type s} [Groupoid.{t} C] {M : Type a} [Category.{b} M]
    {D : Type s'} [Groupoid.{t'} D] {N : Type a'} [Category.{b'} N]
    {T : X.C ⥤ C} {U : C ⥤ X.C} (h : T ⋙ U ≅ 𝟭 X.C) (F : X.M ⥤ M)
    {S : Y.C ⥤ D} {V : D ⥤ Y.C} (k : S ⋙ V ≅ 𝟭 Y.C) (G : Y.M ⥤ N)
    {A : Type m} {B : Type n} (j : X.E ≃ A) (l : Y.E ≃ B)
    (r : Formula (EndpointFiber (U ⋙ X.P ⋙ F) (F.obj X.a)) A) (R : Set A)
    (q : Formula (EndpointFiber (V ⋙ Y.P ⋙ G) (G.obj Y.a)) B) (Q : Set B)
    (f : Route X Y) {L : M ⥤ N} (σ : f.B ⋙ G ≅ F ⋙ L)

/-- 端点、固定対象、値の三つの条件を元のデータから得る。 -/
theorem commutes : Route.Commutes (compare h F k G j l r R q Q f σ) where
  endpoint c := by
    let e : (f.L ⋙ S) ⋙ (V ⋙ Y.P ⋙ G) ≅ X.P ⋙ F ⋙ L :=
      Functor.isoWhiskerLeft f.L (Functor.isoWhiskerRight k (Y.P ⋙ G)) ≪≫
      Functor.isoWhiskerRight f.e G ≪≫ Functor.isoWhiskerLeft X.P σ
    change ((f.L ⋙ S) ⋙ (V ⋙ Y.P ⋙ G)).map (h.inv.app c) ≫
        e.hom.app ((T ⋙ U).obj c) ≫ (X.P ⋙ F ⋙ L).map (h.hom.app c) =
      ((Y.P ⋙ G).map (k.hom.app (f.L.obj c)) ≫ G.map (f.e.hom.app c)) ≫
        σ.hom.app (X.P.obj c)
    rw [e.hom.naturality_assoc (h.inv.app c),← CategoryTheory.Functor.map_comp,h.inv_hom_id_app,
      CategoryTheory.Functor.map_id,Category.comp_id,Category.assoc]
    rfl
  fixed := by
    change σ.hom.app X.a ≫ L.map (𝟙 _) ≫ σ.inv.app X.a ≫ G.map f.δ.hom =
      G.map f.δ.hom ≫ 𝟙 _
    rw [L.map_id]
    change σ.hom.app X.a ≫ 𝟙 ((F ⋙ L).obj X.a) ≫ σ.inv.app X.a ≫ G.map f.δ.hom = _
    rw [Category.id_comp,Iso.hom_inv_id_app_assoc,Category.comp_id]
  values x := congrArg (fun y => l (f.j y)) (j.symm_apply_apply x).symm

end SHIGURE.Transport.Solution.Complete.Reindex
