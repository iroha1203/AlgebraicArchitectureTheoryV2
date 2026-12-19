import Formal.SHIGURE.Part5.Diagnostics.ConeSequence

/-!
# 第16章 §16.2　写像錐の座標と微分

## Implementation notes

Mathlib の `mappingCone` はシフトした始域を先に置く。本文の順序に移す
`coordinates` に二項直和の射影を合成し、二つの成分から微分を決定する。
各次数の分裂を複体の直和分解とみなすと、第一成分に現れる比較写像を失う。

以下の API 補題の複体、コチェイン写像、整数次数は §16.2 の入力である。
アーベル圏の仮定は診断係数の加群圏では Mathlib の `ModuleCat` のインスタンスが与える。
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Preadditive CochainComplex

namespace SHIGURE.Diagnostic.Cone

variable {C : Type*} [Category* C] [Abelian C]
  {D E : CochainComplex C ℤ} (F : D ⟶ E) (i : ℤ)

/-- §16.2 の比較 `F` に対する `coordinates` の第一射影。終域の次数 `i` の成分を取り出す。 -/
theorem coordinates_hom_fst :
    (coordinates F i).hom ≫ biprod.fst = (mappingCone.snd F).v i i (add_zero i) :=
  biprod.lift_fst _ _

/-- §16.2 の比較 `F` に対する `coordinates` の第二射影。始域の次数 `i+1` の成分を取り出す。 -/
theorem coordinates_hom_snd :
    (coordinates F i).hom ≫ biprod.snd = (mappingCone.fst F).1.v i (i+1) rfl :=
  biprod.lift_snd _ _

/-- §16.2 の任意のコチェイン写像で、短完全列の包含は `coordinates` で `y ↦ (y, 0)` となる。 -/
theorem inr_f_coordinates_hom :
    (mappingCone.inr F).f i ≫ (coordinates F i).hom = biprod.inl := by
  apply biprod.hom_ext
  · rw [assoc, coordinates_hom_fst, mappingCone.inr_f_snd_v, biprod.inl_fst]
  · rw [assoc, coordinates_hom_snd, mappingCone.inr_f_fst_v, biprod.inl_snd]

/-- §16.2 の任意のコチェイン写像で、短完全列の射影 `proj` は第二座標を符号を保って返す。 -/
theorem coordinates_hom_snd_eq_proj_f :
    (coordinates F i).hom ≫ biprod.snd = (proj F).f i :=
  coordinates_hom_snd F i

/-- §16.2 の写像錐の微分の第一座標。コチェイン写像 `F` の項は `d'y` に加える。 -/
theorem d_coordinates_hom_fst :
    (mappingCone F).d i (i+1) ≫ (coordinates F (i+1)).hom ≫ biprod.fst =
      ((coordinates F i).hom ≫ biprod.fst) ≫ E.d i (i+1) +
      ((coordinates F i).hom ≫ biprod.snd) ≫ F.f (i+1) := by
  rw [coordinates_hom_fst, coordinates_hom_fst, coordinates_hom_snd]
  exact (mappingCone.d_snd_v F i (i+1) rfl).trans (add_comm _ _)

/-- §16.2 の写像錐の微分の第二座標。任意の比較で始域のシフトに由来する負号が付く。 -/
theorem d_coordinates_hom_snd :
    (mappingCone F).d i (i+1) ≫ (coordinates F (i+1)).hom ≫ biprod.snd =
      -(((coordinates F i).hom ≫ biprod.snd) ≫ D.d (i+1) (i+1+1)) := by
  rw [coordinates_hom_snd, coordinates_hom_snd]
  simpa only [neg_comp] using mappingCone.d_fst_v F i (i+1) (i+1+1) rfl rfl

end SHIGURE.Diagnostic.Cone
