import Formal.SHIGURE.Part5.Spectral.TestSmooth

/-!
# 定理D.8・16.32　フレーム不変な読み出しの正則 torsor 上での値

## Implementation notes

読み出しの値域を固定し、係数基底を経由しない射も扱う。作用と射影との合成が
等しければ、正則 torsor の上では元の係数点が値を与える。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry
open CartesianMonoidalCategory
open scoped MonoidalCategory
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)
  {Z T : Scheme.{u}} (h : X.left ⟶ Z)

/-- 定理D.8 の不変な読み出しは、正則 torsor 上では係数点の値の引き戻し。 -/
theorem regular_value
    (hi : a.action.left ≫ h = (fst X G.X).left ≫ h)
    {b : T ⟶ S} (x : Over.mk b ⟶ X) :
    (regularQuotientObject a x).torsor.total.hom ≫ x.left ≫ h =
      (regularQuotientObject a x).map.left ≫ h := by
  let m := CartesianMonoidalCategory.lift (regularBaseProjection G b ≫ x)
    (regularGroupProjection G b)
  change (regularBaseProjection G b).left ≫ x.left ≫ h = (m.left ≫ a.action.left) ≫ h
  have e : m ≫ fst X G.X = regularBaseProjection G b ≫ x := lift_fst _ _
  rw [Category.assoc, hi, ← Category.assoc m.left]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun f => f.left ≫ h) e.symm)

/-- 定理D.8 の試験の同型を通じた値の輸送。 -/
theorem value_of_hom {Q R : QuotientObject a T} (e : Q ⟶ R) (d : T ⟶ Z)
    (hd : R.torsor.total.hom ≫ d = R.map.left ≫ h) :
    Q.torsor.total.hom ≫ d = Q.map.left ≫ h := by
  have w : e.iso.iso.hom.left ≫ R.map.left = Q.map.left :=
    congrArg (fun f => f.left) e.preservesMap
  rw [← e.overTest, Category.assoc, hd, ← Category.assoc, w]

/-- 定理D.8 の任意の基底変更に沿った読み出しの値。 -/
theorem value_baseChange (Q : QuotientObject a T) (d : T ⟶ Z)
    (hd : Q.torsor.total.hom ≫ d = Q.map.left ≫ h) {T' : Scheme.{u}} (f : T' ⟶ T) :
    (Q.baseChange f).torsor.total.hom ≫ f ≫ d = (Q.baseChange f).map.left ≫ h := by
  change pullback.snd Q.torsor.total.hom f ≫ f ≫ d =
    (pullback.fst Q.torsor.total.hom f ≫ Q.map.left) ≫ h
  rw [← Category.assoc, ← pullback.condition, Category.assoc, hd, Category.assoc]

end SHIGURE.Diagnostic.Tests
