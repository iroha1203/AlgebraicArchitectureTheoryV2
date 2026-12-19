import Formal.SHIGURE.Part5.Transport.MixedHorizontal

/-!
# 命題14.6c　比較と前後の関手の合成

## Implementation notes

水平合成の片方を恒等比較にする。これにより、複数の段階を通る二つの比較を
どちらも端点だけから定まる標準比較に帰着できる。
-/

open CategoryTheory
universe u₁ u₂ u₃ v₁ v₂ v₃
namespace SHIGURE.Transport.Multilinear.Mixed

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  {F F' : C ⥤ D} {G G' : D ⥤ C} {H H' : D ⥤ E} {K K' : E ⥤ D}

/-- 前の段を固定した標準比較。 -/
theorem before (a : F ⊣ G) (b : H ⊣ K) (b' : H' ⊣ K') (e : K = K') :
    Functor.isoWhiskerLeft F (canonical b b' e) =
      canonical (a.comp b) (a.comp b') (by rw [e]) := by
  simpa only [canonical_refl,Functor.isoWhiskerRight_refl,Iso.refl_trans] using
    canonical_horizontal a a rfl b b' e

/-- 後の段を固定した標準比較。 -/
theorem after (a : F ⊣ G) (a' : F' ⊣ G') (e : G = G') (b : H ⊣ K) :
    Functor.isoWhiskerRight (canonical a a' e) H =
      canonical (a.comp b) (a'.comp b) (by rw [e]) := by
  simpa only [canonical_refl,Functor.isoWhiskerLeft_refl,Iso.trans_refl] using
    canonical_horizontal a a' e b b rfl

/-- 同じ底射について与えた随伴の、等しい添字間での比較。 -/
theorem canonical_congr {I : Type*} {L : I → C ⥤ D} {R : I → D ⥤ C}
    (a : ∀ i, L i ⊣ R i) {i j : I} (e : i = j) :
    eqToIso (congrArg L e) = canonical (a i) (a j) (congrArg R e) := by
  subst j
  exact (canonical_refl (a i)).symm

end SHIGURE.Transport.Multilinear.Mixed
