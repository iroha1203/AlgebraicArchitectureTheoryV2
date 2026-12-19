import Formal.SHIGURE.Part5.Transport.MarkedImage

/-!
# 構成15.6　元の圏での比較と変更

## Implementation notes

比較と変更は矢印圏のデータとして保ち、本文の順で可換式を受け取る。
別の組の型を導入すると矢印圏との間で対象と射を移し替える必要があるため、
射影で元の圏の成分を読み出す。正規化後の成分には両端の冪等射を残し、
定義15.7 の群準同型と同じ表示にする。
-/

open CategoryTheory CategoryTheory.Idempotents

universe v u
noncomputable section
namespace SHIGURE.Transport.Normalization.Marked

variable {C : Type u} [Category.{v} C]

namespace Comparison

/-- 構成15.6 の対象を比較、二つの冪等射と本文の整合条件から作る。
射影は元の対象と射に簡約する。 -/
@[simps! left_point_X left_point_p right_point_X right_point_p hom_f]
def mk {X Y : C} (c : X ⟶ Y) (e : X ⟶ X) (d : Y ⟶ Y)
    (he : e ≫ e = e) (hd : d ≫ d = d) (hc : c ≫ d = e ≫ c) : Comparison C :=
  Arrow.mk (X := ⟨⟨X, e, he⟩⟩) (Y := ⟨⟨Y, d, hd⟩⟩) ⟨c, hc.symm⟩

variable {P Q : Comparison C}

/-- 構成15.6 の対象を両端の冪等性と比較の可換性から再構成すると元の対象に戻る。 -/
@[simp] theorem mk_eta (P : Comparison C) :
    mk P.hom.f P.left.point.p P.right.point.p P.left.point.idem P.right.point.idem
      P.hom.comm.symm = P :=
  Arrow.mk_eq P

/-- 構成15.6 の変更を元の圏の射の対と三つの可換式から作る。
左右の射影は入力の射に簡約する。 -/
@[simps! left_f right_f]
def homMk (a : P.left.point.X ⟶ Q.left.point.X) (b : P.right.point.X ⟶ Q.right.point.X)
    (hc : P.hom.f ≫ b = a ≫ Q.hom.f)
    (ha : P.left.point.p ≫ a = a ≫ Q.left.point.p)
    (hb : P.right.point.p ≫ b = b ≫ Q.right.point.p) : P ⟶ Q :=
  Arrow.homMk ⟨a, ha⟩ ⟨b, hb⟩ (hom_ext hc.symm)

/-- 構成15.6 の任意の変更から `homMk` の三つの可換式を取り出す。 -/
theorem comm (f : P ⟶ Q) :
    P.hom.f ≫ f.right.f = f.left.f ≫ Q.hom.f ∧
    P.left.point.p ≫ f.left.f = f.left.f ≫ Q.left.point.p ∧
    P.right.point.p ≫ f.right.f = f.right.f ≫ Q.right.point.p :=
  ⟨congrArg (fun g : P.left ⟶ Q.right => g.f) (Arrow.w f).symm, f.left.comm, f.right.comm⟩

/-- 構成15.6 の変更を `comm` の可換式で再構成すると元の射に戻る。 -/
@[simp] theorem homMk_eta (f : P ⟶ Q) :
    homMk f.left.f f.right.f (comm f).1 (comm f).2.1 (comm f).2.2 = f :=
  Arrow.hom_ext _ _ rfl rfl

end Comparison

variable {P Q : Comparison C}

/-- 構成15.6 の忘却後の対象を元の比較が定める矢印に簡約する。 -/
@[simp] theorem forget_obj (P : Comparison C) :
    (forget C).obj P = Arrow.mk P.hom.f := rfl

/-- 構成15.6 の忘却後の変更の左成分を元の射に簡約する。 -/
@[simp] theorem forget_map_left (f : P ⟶ Q) : ((forget C).map f).left = f.left.f := rfl

/-- 構成15.6 の忘却後の変更の右成分を元の射に簡約する。 -/
@[simp] theorem forget_map_right (f : P ⟶ Q) : ((forget C).map f).right = f.right.f := rfl

/-- 構成15.6 の端点の観測を指定された Karoubi 圏の対象に簡約する。 -/
@[simp] theorem observe_obj (X : Marked C) : (observe C).obj X = X.point := rfl

/-- 構成15.6 の端点の変更を観測した射の成分を `compress_f` の合成に簡約する。 -/
@[simp] theorem observe_map_f {X Y : Marked C} (a : X ⟶ Y) :
    ((observe C).map a).f = X.point.p ≫ a.f ≫ Y.point.p :=
  compress_f a

/-- 構成15.6 の正規化後の左端を比較の始域とその冪等射の組に簡約する。 -/
@[simp] theorem normalize_obj_left (P : Comparison C) :
    ((normalize C).obj P).left = P.left.point := rfl

/-- 構成15.6 の正規化後の右端を比較の終域とその冪等射の組に簡約する。 -/
@[simp] theorem normalize_obj_right (P : Comparison C) :
    ((normalize C).obj P).right = P.right.point := rfl

/-- 構成15.6 の対象の正規化を `compress_f` により元の比較と冪等射の合成に簡約する。 -/
@[simp] theorem normalize_obj_hom_f (P : Comparison C) :
    ((normalize C).obj P).hom.f = P.left.point.p ≫ P.hom.f ≫ P.right.point.p :=
  compress_f P.hom

/-- 構成15.6 の変更の正規化を左成分で読み、`compress_f` の合成に簡約する。 -/
@[simp] theorem normalize_map_left_f (f : P ⟶ Q) :
    ((normalize C).map f).left.f = P.left.point.p ≫ f.left.f ≫ Q.left.point.p :=
  compress_f f.left

/-- 構成15.6 の変更の正規化を右成分で読み、`compress_f` の合成に簡約する。 -/
@[simp] theorem normalize_map_right_f (f : P ⟶ Q) :
    ((normalize C).map f).right.f = P.right.point.p ≫ f.right.f ≫ Q.right.point.p :=
  compress_f f.right

end SHIGURE.Transport.Normalization.Marked
