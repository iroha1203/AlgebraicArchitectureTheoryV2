import Formal.SHIGURE.Part2.Schemes.FppfSubcanonical

/-!
# 定理D.8・16.32　固定値域への読み出しの貼り合わせ

## Implementation notes

フレーム torsor の射影 `p` について使うのは fppf 局所切断だけである。
重なりで一方の切断を使って両方の値を同じフレームで比較できるため、
局所値の整合性を別に仮定せず、任意のスキームを値域とする射の降下に帰着する。
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace SHIGURE.Diagnostic.Tests

/-- 定理D.8 の試験スキーム上での降下を支える補題。
フレーム torsor の局所自明化が被覆 `C` と切断 `l`、等式 `wl` を与える。
局所フレームで読み出した値 `m` が全空間の読み出し `b` に戻る等式 `wm` は、
定理D.8 のフレーム変更不変性を局所自明化上で使う箇所である。 -/
theorem paste_value {E T Z : Scheme.{u}} (p : E ⟶ T) (b : E ⟶ Z)
    (C : SchemeDescent.FppfCover.{u,u} T)
    (m : ∀ i, C.X i ⟶ Z) (l : ∀ i, C.X i ⟶ E)
    (wl : ∀ i, l i ≫ p = C.f i)
    (wm : ∀ i, pullback.snd p (C.f i) ≫ m i = pullback.fst p (C.f i) ≫ b) :
    ∃! d : T ⟶ Z, p ≫ d = b := by
  have recover {U : Scheme.{u}} (i : C.I₀) (r : U ⟶ E) (u : U ⟶ C.X i)
      (w : r ≫ p = u ≫ C.f i) : u ≫ m i = r ≫ b := by
    simpa only [pullback.lift_snd_assoc, pullback.lift_fst_assoc] using
      congrArg (pullback.lift r u w ≫ ·) (wm i)
  have compatible : Presieve.Arrows.Compatible (yoneda.obj Z) C.f m := by
    intro i j U u v w
    have wi : (u ≫ l i) ≫ p = u ≫ C.f i := by rw [Category.assoc, wl]
    exact (recover i _ u wi).trans (recover j _ v (wi.trans w)).symm
  obtain ⟨d, hd, _⟩ := SchemeDescent.fppfSchemeMaps_existUnique C m compatible
  have desc : p ≫ d = b := by
    apply SchemeDescent.fppfCover_hom_ext (C.pullback₁ p)
    intro i
    change pullback.fst p (C.f i) ≫ p ≫ d = pullback.fst p (C.f i) ≫ b
    rw [← Category.assoc, pullback.condition, Category.assoc, hd, wm]
  refine ⟨d, desc, fun e he => ?_⟩
  apply SchemeDescent.fppfCover_hom_ext C
  intro i
  rw [← wl i, Category.assoc, he, Category.assoc, desc]

end SHIGURE.Diagnostic.Tests
