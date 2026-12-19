import Formal.SHIGURE.Part5.Transport.MixedBase
import Formal.SHIGURE.Part5.Transport.MixedWhisker

/-!
# 命題14.6c　混合底圏での単位と三段階の整合性

## Implementation notes

理論射は導出による同値類なので、代表の選び方によらない引き戻しを固定する。
合成の括弧を変えた二つの射は底圏で等しい。等式による輸送も標準比較として扱い、
結合子と単位子を含む二つの経路を比較する。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {X Y Z W : Base k}

/-- 混合底圏で二つの変更を続ける場合の比較。 -/
def comp (f : X ⟶ Y) (g : Y ⟶ Z) : push f ⋙ push g ≅ push (f ≫ g) :=
  canonical ((adj f).comp (adj g)) (adj (f ≫ g)) (pull_comp f g)

/-- 混合底圏の恒等射の比較。 -/
def ident (X : Base k) : push (𝟙 X) ≅ 𝟭 _ :=
  canonical (adj (𝟙 X)) Adjunction.id (pull_id X)

/-- 三段階の混合合成では二つの経路が自然同型として等しい。 -/
theorem assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    Functor.isoWhiskerRight (comp f g) (push h) ≪≫ comp (f ≫ g) h ≪≫
      eqToIso (congrArg push (Category.assoc f g h)) =
    Functor.associator (push f) (push g) (push h) ≪≫
      Functor.isoWhiskerLeft (push f) (comp g h) ≪≫ comp f (g ≫ h) := by
  unfold comp
  rw [canonical_congr adj (Category.assoc f g h),canonical_assoc (adj f) (adj g) (adj h),
    after _ _ _ (adj h),before (adj f)]
  simp only [canonical_trans]

/-- 混合底圏で先に恒等射を置く場合の整合性。 -/
theorem id_comp (f : X ⟶ Y) :
    comp (𝟙 X) f ≪≫ eqToIso (congrArg push (Category.id_comp f)) =
      Functor.isoWhiskerRight (ident X) (push f) ≪≫ Functor.leftUnitor (push f) := by
  unfold comp ident
  rw [canonical_congr adj (Category.id_comp f),canonical_left (adj f),after _ _ _ (adj f)]
  simp only [canonical_trans]

/-- 混合底圏で後に恒等射を置く場合の整合性。 -/
theorem comp_id (f : X ⟶ Y) :
    comp f (𝟙 Y) ≪≫ eqToIso (congrArg push (Category.comp_id f)) =
      Functor.isoWhiskerLeft (push f) (ident Y) ≪≫ Functor.rightUnitor (push f) := by
  unfold comp ident
  rw [canonical_congr adj (Category.comp_id f),canonical_right (adj f),before (adj f)]
  simp only [canonical_trans]

/-- 混合底の合成比較を引き戻しの合成により計算する。 -/
theorem comp_eq_canonical (f : X ⟶ Y) (g : Y ⟶ Z) : comp f g =
    canonical ((adj f).comp (adj g)) (adj (f ≫ g)) (pull_comp f g) := rfl

end SHIGURE.Transport.Multilinear.Mixed.Base
