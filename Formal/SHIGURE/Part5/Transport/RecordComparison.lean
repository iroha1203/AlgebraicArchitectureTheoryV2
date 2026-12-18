import Formal.SHIGURE.Part5.Transport.ExactFiber

/-!
# 命題14.6　標準射を固定する合成比較

## Implementation notes

二つの持ち上げを実際に合成し、すでに構成した座標間の比較を適用する。
合成した輸送は対象と射の共役を展開すると二段の輸送に一致する。
対象ごとの一意性により、標準射との可換式だけで自然同型が定まる。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Exact.FiberLift
variable {E : Type u} {B : Type v} [Category.{w} E] [Category.{z} B]
  {p : E ⥤ B} {a b c : B} {e : a ≅ b} {f : b ≅ c}
  (F : FiberLift p e) (G : FiberLift p f) (H : FiberLift p (e ≪≫ f))

/-- 何も動かさない座標とその標準射。 -/
def trivial (p : E ⥤ B) (a : B) : FiberLift p (Iso.refl a) where
  obj := id
  iso X := Iso.refl X.val
  over X := (𝟙 X : X ⟶ X).property

/-- 二つの完全対応の標準射を順に適用する。 -/
def together : FiberLift p (e ≪≫ f) where
  obj X := G.obj (F.obj X)
  iso X := F.iso X ≪≫ G.iso (F.obj X)
  over X := by
    letI := F.over X
    letI := G.over (F.obj X)
    exact IsHomLift.comp p e.hom f.hom (F.iso X).hom (G.iso (F.obj X)).hom

/-- 二度の共役は合成による共役である。 -/
def sequential : F.functor ⋙ G.functor ≅ (F.together G).functor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y k
    rw [Iso.refl_hom,Iso.refl_hom,Category.comp_id,Category.id_comp]
    apply Subtype.ext
    change (G.iso (F.obj X)).inv ≫ ((F.iso X).inv ≫ k.val ≫ (F.iso Y).hom) ≫
      (G.iso (F.obj Y)).hom =
      ((G.iso (F.obj X)).inv ≫ (F.iso X).inv) ≫ k.val ≫
        (F.iso Y).hom ≫ (G.iso (F.obj Y)).hom
    simp only [Category.assoc])

/-- 二段の輸送から直接の輸送への標準自然同型。 -/
def comparison : F.functor ⋙ G.functor ≅ H.functor :=
  F.sequential G ≪≫ (F.together G).compareIso H

/-- 比較の成分は二つの座標を逆に戻した後で直接の座標を選ぶ。 -/
theorem comparison_val (X : p.Fiber a) :
    ((F.comparison G H).hom.app X).val =
      (G.iso (F.obj X)).inv ≫ (F.iso X).inv ≫ (H.iso X).hom := by
  change 𝟙 _ ≫ ((G.iso (F.obj X)).inv ≫ (F.iso X).inv) ≫ (H.iso X).hom = _
  rw [Category.id_comp,Category.assoc]

/-- 比較は合成した標準射を直接の標準射へ送る。 -/
theorem comparison_comm (X : p.Fiber a) :
    (F.iso X).hom ≫ (G.iso (F.obj X)).hom ≫ ((F.comparison G H).hom.app X).val =
      (H.iso X).hom := by
  rw [comparison_val,Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc]

/-- 標準射を固定する全ての自然変換についての一意性。 -/
theorem comparison_unique (k : F.functor ⋙ G.functor ⟶ H.functor)
    (h : ∀ X, (F.iso X).hom ≫ (G.iso (F.obj X)).hom ≫ (k.app X).val = (H.iso X).hom) :
    k = (F.comparison G H).hom := by
  apply NatTrans.ext
  funext X
  apply Subtype.ext
  apply (cancel_epi (G.iso (F.obj X)).hom).mp
  apply (cancel_epi (F.iso X).hom).mp
  rw [h,comparison_comm]

end SHIGURE.Transport.Exact.FiberLift
