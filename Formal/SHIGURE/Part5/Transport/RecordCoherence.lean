import Formal.SHIGURE.Part5.Transport.RecordComparison

/-!
# 命題14.6　恒等比較と合成の整合

## Implementation notes

各底射と合成底射に対する構成14.4の座標は独立に取る。底の同型の結合律・単位律は
等式なので、`comparisonOfEq` で直接の底射を合成に書き換えてから合成比較を使う。
合成した座標を直接の座標として指定すると、異なる座標を取るときの整合性が失われる。
関手の側では結合子と左右の単位子を明示し、自然変換の等式として整合性を述べる。
-/

open CategoryTheory

universe u v w z

noncomputable section
namespace SHIGURE.Transport.Exact.FiberLift

variable {E : Type u} {B : Type v} [Category.{w} E] [Category.{z} B]
  {p : E ⥤ B} {a b c d : B} {e : a ≅ b} {f : b ≅ c} {g : c ≅ d}
  (I : FiberLift p (Iso.refl a))

/-- 命題14.6 の恒等比較。恒等底射の任意の持ち上げを、標準射の逆で元の座標へ戻す。 -/
def identityComparison : I.functor ≅ 𝟭 (p.Fiber a) :=
  NatIso.ofComponents (fun X => {
    hom := ⟨(I.iso X).inv, I.over_inv X⟩
    inv := ⟨(I.iso X).hom, I.over X⟩
    hom_inv_id := Subtype.ext (I.iso X).inv_hom_id
    inv_hom_id := Subtype.ext (I.iso X).hom_inv_id }) (by
      intro X Y k
      apply Subtype.ext
      change ((I.iso X).inv ≫ k.val ≫ (I.iso Y).hom) ≫ (I.iso Y).inv =
        (I.iso X).inv ≫ k.val
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])

/-- 命題14.6 の恒等比較の成分を、構成14.4 で選んだ標準同型に戻す。 -/
theorem identityComparison_val (X : p.Fiber a) :
    (I.identityComparison.hom.app X).val = (I.iso X).inv := rfl

/-- 命題14.6 の恒等比較は選んだ標準射を恒等射に送る。 -/
theorem identityComparison_comm (X : p.Fiber a) :
    (I.iso X).hom ≫ (I.identityComparison.hom.app X).val = 𝟙 X.val :=
  (I.iso X).hom_inv_id

/-- 命題14.6 の持ち上げ固定条件が、全ての自然変換の中で恒等比較を特徴づける。 -/
theorem identityComparison_unique (k : I.functor ⟶ 𝟭 (p.Fiber a))
    (h : ∀ X, (I.iso X).hom ≫ (k.app X).val = 𝟙 X.val) :
    k = I.identityComparison.hom := by
  apply NatTrans.ext
  funext X
  apply Subtype.ext
  apply (cancel_epi (I.iso X).hom).mp
  rw [h, identityComparison_comm]

variable (F : FiberLift p e) (G : FiberLift p f)

/-- 命題14.6 の合成比較を、合成と等しい底射上で選んだ直接の輸送に適用する。 -/
def comparisonOfEq {u : a ≅ c} (K : FiberLift p u) (h : e ≪≫ f = u) :
    F.functor ⋙ G.functor ≅ K.functor := by
  subst u
  exact F.comparison G K

/-- 底射を等式で同定した命題14.6 の比較も同じ標準射の式で計算できる。 -/
theorem comparisonOfEq_val {u : a ≅ c} (K : FiberLift p u) (h : e ≪≫ f = u)
    (X : p.Fiber a) :
    ((F.comparisonOfEq G K h).hom.app X).val =
      (G.iso (F.obj X)).inv ≫ (F.iso X).inv ≫ (K.iso X).hom := by
  subst u
  exact F.comparison_val G K X

/-- 命題14.6 の結合律。各段と合成に対して独立に標準射を選んでも両経路が一致する。 -/
theorem comparison_assoc (H : FiberLift p g) (FG : FiberLift p (e ≪≫ f))
    (GH : FiberLift p (f ≪≫ g)) (FGH : FiberLift p (e ≪≫ f ≪≫ g)) :
    Functor.whiskerRight (F.comparison G FG).hom H.functor ≫
        (FG.comparisonOfEq H FGH (Iso.trans_assoc e f g)).hom =
      (Functor.associator F.functor G.functor H.functor).hom ≫
        Functor.whiskerLeft F.functor (G.comparison H GH).hom ≫
          (F.comparison GH FGH).hom := by
  apply NatTrans.ext
  funext X
  apply Subtype.ext
  change ((H.iso (G.obj (F.obj X))).inv ≫ ((F.comparison G FG).hom.app X).val ≫
      (H.iso (FG.obj X)).hom) ≫
        ((FG.comparisonOfEq H FGH (Iso.trans_assoc e f g)).hom.app X).val =
    𝟙 _ ≫ ((G.comparison H GH).hom.app (F.obj X)).val ≫
      ((F.comparison GH FGH).hom.app X).val
  simp only [comparison_val, comparisonOfEq_val, Category.id_comp, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- 命題14.6 の左単位整合。始点での恒等比較を輸送する経路と合成比較が一致する。 -/
theorem comparison_id_comp :
    (I.comparisonOfEq F F (Iso.refl_trans e)).hom =
      Functor.whiskerRight I.identityComparison.hom F.functor ≫
        (Functor.leftUnitor F.functor).hom := by
  apply NatTrans.ext
  funext X
  apply Subtype.ext
  change ((I.comparisonOfEq F F (Iso.refl_trans e)).hom.app X).val =
    ((F.iso (I.obj X)).inv ≫ (I.iso X).inv ≫ (F.iso X).hom) ≫ 𝟙 _
  rw [comparisonOfEq_val, Category.comp_id]

/-- 命題14.6 の右単位整合。終点で恒等比較を適用する経路と合成比較が一致する。 -/
theorem comparison_comp_id (J : FiberLift p (Iso.refl b)) :
    (F.comparisonOfEq J F (Iso.trans_refl e)).hom =
      Functor.whiskerLeft F.functor J.identityComparison.hom ≫
        (Functor.rightUnitor F.functor).hom := by
  apply NatTrans.ext
  funext X
  apply Subtype.ext
  change ((F.comparisonOfEq J F (Iso.trans_refl e)).hom.app X).val =
    (J.iso (F.obj X)).inv ≫ 𝟙 _
  rw [comparisonOfEq_val, Iso.inv_hom_id]

end SHIGURE.Transport.Exact.FiberLift
