import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialPullIso
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialPointComp
import Formal.SHIGURE.Part5.Transport.ProtocolBaseComposition

/-!
# 構成14.10b　印の恒等・合成と辺の制限

## Implementation notes

係数変更とテストの変更を別々に指定し、両者が定める三角形を貼り合わせる。
恒等・合成を等式だけで扱うと引き戻した加群層の違いが消えるので、
標準同型の成分で印を読み直してから設定14.9 の観測の比較に渡す。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
open Carrier Change
variable {X Y Z T S R : Scheme.{u}} {q : T ⟶ X} {g : S ⟶ Y} {r : R ⟶ Z}
    (f : Y ⟶ X) (t : Over.mk (g ≫ f) ⟶ Over.mk q)
    (k : Z ⟶ Y) (l : Over.mk (r ≫ k) ⟶ Over.mk g)

/-- 恒等の係数変更に対するテストの右単位比較。 -/
def testId (q : T ⟶ X) : Over.mk (q ≫ 𝟙 X) ⟶ Over.mk q :=
  (Over.mapId X).hom.app (Over.mk q)

/-- 構成14.10b の二段の係数変更に対するテストの貼り合わせ。 -/
def composite : Over.mk (r ≫ k ≫ f) ⟶ Over.mk q :=
  (Over.mapComp k f).hom.app (Over.mk r) ≫ (Over.map f).map l ≫ t

/-- 貼り合わせに使う標準比較のテスト射を構造射の結合則で表す。 -/
theorem composite_eq :
    (Over.homMk (𝟙 R) ((Category.id_comp ((r ≫ k) ≫ f)).trans (Category.assoc r k f)) :
      Over.mk (r ≫ k ≫ f) ⟶ Over.mk ((r ≫ k) ≫ f)) ≫
      ((Over.map f).map l : Over.mk ((r ≫ k) ≫ f) ⟶ Over.mk (g ≫ f)) ≫ t =
        composite f t k l :=
  Over.OverMorphism.ext rfl

/-- テストの構造射の等式を往復すると元の印に戻る。 -/
private theorem congr_cancel {q' : T ⟶ X} (w : q = q') (E : X.Modules) (x : ModulePoint E q) :
    (x ≫ (Scheme.Modules.pullbackCongr w).hom.app E) ≫
      (Scheme.Modules.pullbackCongr w.symm).hom.app E = x := by
  subst q'
  change (x ≫ 𝟙 _) ≫ 𝟙 _ = x
  rw [Category.comp_id, Category.comp_id]

/-- 恒等係数変更で運んだ印を加群層の単位比較で元の印に戻す。 -/
theorem mark_id (A : Carrier X) (x : (points q).obj A) :
    (points q).map ((pullId X).hom.app A) ((mark (𝟙 X) (testId q)).app A x) = x := by
  rw [pullId_apply, modulePullback_mapId_hom]
  change (modulePointPullbackOver (testId q) A.obj x ≫
      (Scheme.Modules.pullbackComp q (𝟙 X)).inv.app A.obj) ≫ _ = x
  rw [Category.assoc, Iso.inv_hom_id_app_assoc]
  have h : modulePointPullbackOver (testId q) A.obj x =
      x ≫ (Scheme.Modules.pullbackCongr (Category.comp_id q).symm).hom.app A.obj :=
    point_congr (Category.comp_id q).symm A.obj x
  rw [h]
  exact congr_cancel (Category.comp_id q).symm A.obj x

/-- 二度目のテスト上で得た切断を底の合成比較で読み替える。 -/
private theorem composition_formula (E : X.Modules)
    (y : ModulePoint ((Scheme.Modules.pullback f).obj E) (r ≫ k)) :
    (y ≫ (Scheme.Modules.pullbackComp r k).inv.app ((Scheme.Modules.pullback f).obj E)) ≫
        (Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp k f).hom.app E) =
      ((y ≫ (Scheme.Modules.pullbackComp (r ≫ k) f).hom.app E) ≫
        (Scheme.Modules.pullbackCongr (Category.assoc r k f)).hom.app E) ≫
        (Scheme.Modules.pullbackComp r (k ≫ f)).inv.app E := by
  apply (cancel_mono ((Scheme.Modules.pullbackComp r (k ≫ f)).hom.app E)).mp
  simp only [Category.assoc, modulePullback_assoc_hom, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app, Category.comp_id]

/-- 相対テストの合成後に構造射の表示を換えたときの印を、貼り合わせた射で読む。 -/
private theorem composite_point {p : S ⟶ X} {a b : R ⟶ X} (w : a = b)
    (u : Over.mk p ⟶ Over.mk q) (v : Over.mk a ⟶ Over.mk p)
    (z : Over.mk b ⟶ Over.mk q)
    (e : (Over.homMk (𝟙 R) ((Category.id_comp a).trans w) : Over.mk b ⟶ Over.mk a) ≫
      v ≫ u = z) (E : X.Modules) (x : ModulePoint E q) :
    modulePointPullbackOver v E (modulePointPullbackOver u E x) ≫
      (Scheme.Modules.pullbackCongr w).hom.app E = modulePointPullbackOver z E x := by
  rw [point_comp u v, ← point_congr w, point_comp, e]

/-- 二段の印の引き戻しを底の合成比較の下で直接の引き戻しと同定する。 -/
theorem mark_comp (A : Carrier X) (x : (points q).obj A) :
    (points r).map ((pullComp f k).hom.app A)
      ((mark k l).app ((pull f).obj A) ((mark f t).app A x)) =
        (mark (k ≫ f) (composite f t k l)).app A x := by
  rw [pullComp_apply]
  change (modulePointPullbackOver l ((Scheme.Modules.pullback f).obj A.obj)
      (modulePointPullbackOver t A.obj x ≫ (Scheme.Modules.pullbackComp g f).inv.app A.obj) ≫
      (Scheme.Modules.pullbackComp r k).inv.app ((Scheme.Modules.pullback f).obj A.obj)) ≫
      (Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp k f).hom.app A.obj) =
    modulePointPullbackOver (composite f t k l) A.obj x ≫
      (Scheme.Modules.pullbackComp r (k ≫ f)).inv.app A.obj
  rw [composition_formula f k, point_map f l, Category.assoc (modulePointPullbackOver t A.obj x),
    Iso.inv_hom_id_app, Category.comp_id]
  exact congrArg (fun y => y ≫ (Scheme.Modules.pullbackComp r (k ≫ f)).inv.app A.obj)
    (composite_point (Category.assoc r k f) t ((Over.map f).map l) (composite f t k l)
      (composite_eq f t k l) A.obj x)

variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] (j : L ⥤q V)
    {O : Paths V ⥤ Carrier X}

/-- 構成14.10b の残る頂点で、恒等係数変更の観測値を標準比較で復元する。 -/
theorem value_id (x : Step O (points q)) (a : Paths L) :
    (points q).map ((pullId X).hom.app (O.obj ((paths j).obj a)))
      ((send _ (mark (𝟙 X) (testId q)) (x.keep j)).value a) = x.value ((paths j).obj a) :=
  (compare_keep (pullId X) (mark (𝟙 X) (testId q)) (𝟙 (points q)) mark_id j x a).2.2

/-- 構成14.10b の制限後の印と評価は、二段の係数変更の合成比較と可換する。 -/
theorem mark_value_comp (x : Step O (points q)) (a : Paths L) :
    let y := send _ (mark k l) (send _ (mark f t) (x.keep j))
    let z := (send _ (mark (k ≫ f) (composite f t k l)) x).keep j
    (points r).map ((pullComp f k).hom.app (x.src.left.obj ((paths j).obj a)))
        (y.mark a) = z.mark a ∧
      (points r).map ((pullComp f k).hom.app (O.obj ((paths j).obj a))) (y.value a) = z.value a :=
  (compare_keep (pullComp f k) (twice _ (mark f t) _ (mark k l))
    (mark (k ≫ f) (composite f t k l)) (mark_comp f t k l) j x a).2

end SHIGURE.Transport.Execution.Marked.Poly
