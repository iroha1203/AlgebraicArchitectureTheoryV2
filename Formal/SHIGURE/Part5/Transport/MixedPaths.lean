import Formal.SHIGURE.Part5.Transport.MixedCoherence
import Formal.SHIGURE.Part5.Transport.MixedScalar

/-!
# 命題14.6c　代表での表示と可換正方形

## Implementation notes

理論射の同値類で作った左随伴を、解釈だけ・係数変更だけ・混合した変更それぞれで
計算する。底圏の等しい合成に付随する標準比較を第15章の正方形へ渡す。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {X Y Z W : Base k}

/-- 混合底圏の左随伴は任意の解釈の代表で計算した関手と標準同型になる。 -/
def represented (X Y : Base k)
    (i : SemanticChanges.TensorTheory.Interpretation X.1.obj Y.1.obj) (b : X.2 ⟶ Y.2) :
    left i Y.1.property b ≅ push (arrow X Y i b) :=
  canonical (mixed i Y.1.property b) (adj _) (pull_arrow X Y i b).symm

/-- 二段の代表を同時に変更しても、混合した合成比較は同じである。 -/
theorem represented_comp (X Y Z : Base k)
    (i : SemanticChanges.TensorTheory.Interpretation X.1.obj Y.1.obj)
    (j : SemanticChanges.TensorTheory.Interpretation Y.1.obj Z.1.obj)
    (b : X.2 ⟶ Y.2) (c : Y.2 ⟶ Z.2) :
    Functor.isoWhiskerRight (represented X Y i b) (left j Z.1.property c) ≪≫
      Functor.isoWhiskerLeft (push (arrow X Y i b)) (represented Y Z j c) ≪≫
      comp (arrow X Y i b) (arrow Y Z j c) =
    compose i j Y.1.property Z.1.property b c ≪≫ represented X Z (j.comp i) (b ≫ c) := by
  unfold represented
  rw [comp_eq_canonical,compose_eq_canonical]
  rw [← Iso.trans_assoc,canonical_horizontal,canonical_trans,canonical_trans]
  rfl

/-- 設定15.1 の入力となる二経路の比較。終点の等しい二つの合成を結ぶ。 -/
def squareIso (p : X ⟶ Y) (s : Y ⟶ W) (q : X ⟶ Z) (t : Z ⟶ W)
    (e : p ≫ s = q ≫ t) : push p ⋙ push s ≅ push q ⋙ push t :=
  comp p s ≪≫ eqToIso (congrArg push e) ≪≫ (comp q t).symm

/-- 可換正方形で得る比較は、両側の合成随伴についての標準比較である。 -/
theorem squareIso_eq (p : X ⟶ Y) (s : Y ⟶ W) (q : X ⟶ Z) (t : Z ⟶ W)
    (e : p ≫ s = q ≫ t) :
    squareIso p s q t e = canonical ((adj p).comp (adj s)) ((adj q).comp (adj t))
      ((pull_comp p s).trans ((congrArg pull e).trans (pull_comp q t).symm)) := by
  unfold squareIso
  rw [comp_eq_canonical,comp_eq_canonical]
  rw [canonical_congr adj e,canonical_symm,canonical_trans,canonical_trans]

end SHIGURE.Transport.Multilinear.Mixed.Base
