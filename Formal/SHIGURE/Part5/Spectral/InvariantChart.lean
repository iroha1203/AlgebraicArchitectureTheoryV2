import Formal.SHIGURE.Part5.Spectral.InvariantOrbit

/-!
# 定理D.8・16.32　正則 torsor による固定値域の読み出しの不変性判定

## Implementation notes

恒等点の正則 torsor は群を先に取った積であり、式 (6.4) の右作用は群を後に取る。
積の因子を交換して二つの射を比較する。幾何点だけでの値の検査では冪零元を
区別できないので、一般化された点を使ってスキームの射としての等式を復元する。
-/

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped MonoidalCategory
open SHIGURE.StackGeometry

noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)
  {Z : Scheme.{u}} (h : X.left ⟶ Z)

/-- 定理D.8 直後の必要条件を示す `regularQuotientObject` の補題。
右作用は式 (6.4) に対応し、`e` は固定値域への読み出しの引き戻し一致を
第6章の商アトラスに適用した等式である。 -/
theorem invariant_of_regular
    (e : (regularQuotientObject a (𝟙 X)).torsor.total.hom ≫ h =
      (regularQuotientObject a (𝟙 X)).map.left ≫ h) :
    a.action.left ≫ h = (fst X G.X).left ≫ h := by
  let t := lift (snd X G.X) (fst X G.X)
  have base : t ≫ snd G.X X = fst X G.X := lift_snd _ _
  have orbit : t ≫ lift (snd G.X X) (fst G.X X) ≫ a.action = a.action := by
    rw [comp_lift_assoc, base, lift_fst, lift_fst_snd, Category.id_comp]
  change (snd G.X X).left ≫ h = (regularOrbitMap a (𝟙 X)).left ≫ h at e
  have hx : regularBaseProjection G X.hom ≫ 𝟙 X = regularBaseProjection G X.hom :=
    Category.comp_id _
  rw [regularOrbitMap, hx] at e
  change (snd G.X X).left ≫ h = (lift (snd G.X X) (fst G.X X) ≫ a.action).left ≫ h at e
  rw [← orbit, ← base, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc]
  exact congrArg (fun f => t.left ≫ f) e.symm

/-- 定理D.8 直後の固定値域での不変性を正則 torsor 上で特徴づける補題。
式 (6.4) の右作用と読み出しを固定し、第6章の任意の係数点で値を比較する。 -/
theorem invariant_iff_regular_value :
    a.action.left ≫ h = (fst X G.X).left ≫ h ↔
      ∀ {T : Scheme.{u}} {b : T ⟶ S} (x : Over.mk b ⟶ X),
        (regularQuotientObject a x).torsor.total.hom ≫ x.left ≫ h =
          (regularQuotientObject a x).map.left ≫ h := by
  refine ⟨fun hi _ _ x => regular_value a h hi x, fun he => invariant_of_regular a h ?_⟩
  simpa only [Over.id_left, Category.id_comp] using he (𝟙 X)

end SHIGURE.Diagnostic.Tests
