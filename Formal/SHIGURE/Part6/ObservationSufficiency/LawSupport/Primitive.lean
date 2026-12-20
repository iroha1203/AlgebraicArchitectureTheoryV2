import Formal.SHIGURE.Part5.Diagnostics.CellComparison
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# 定理20.13　支持部分集合上の原始比較

## Implementation notes

Law 族を指定する前に定義16.1 の二つの支持と命題16.2 の対応を固定する。
セルの可視範囲だけを変えられるよう、任意の対応する二範囲と、粗い側からの
逆像の場合を分ける。安全性を検証する射はセル対応の双対から生成する。
-/

namespace SHIGURE.LawSupport

open CategoryTheory Diagnostic HomologicalComplex
universe s u v w r

/-- 定理20.13 の固定する入力。支持比較の結果や特定の Law 族を含めない。 -/
structure Primitive (S : Type s) (T : Type v) (U : Type w) (K M : Cells.{u}) where
  /-- 有限 Source。 -/
  [sources : Finite S]
  /-- 細かい reading。 -/
  fine : S → T
  /-- 粗い reading。 -/
  coarse : S → U
  /-- 細かい値は実現される。 -/
  fine_surj : Function.Surjective fine
  /-- 粗い値は実現される。 -/
  coarse_surj : Function.Surjective coarse
  /-- reading の間の写像。 -/
  ρ : T → U
  /-- 同じ入力に対する二つの観測の分解。 -/
  factor : coarse = ρ ∘ fine
  /-- 細かい側のセル支持。 -/
  left : Support K T
  /-- 粗い側のセル支持。 -/
  right : Support M U
  /-- 細かい側で下位セルに支持を移せる。 -/
  left_mono : left.FaceMono
  /-- 粗い側で下位セルに支持を移せる。 -/
  right_mono : right.FaceMono
  /-- 命題16.2 のセルの像と退化の指定。 -/
  cells : CellMap K M
  /-- 端点と三辺の条件。 -/
  compatible : cells.Compatible
  /-- 非退化な像での支持の保存。 -/
  maps : cells.MapsSupport ρ left right

namespace Primitive

noncomputable section

variable {S : Type s} {T : Type v} {U : Type w} {K M : Cells.{u}}
  (P : Primitive S T U K M) (k : Type r) [Field k]

/-- 定理20.13 の左側の範囲で可視な細セル。 -/
abbrev fineCells (A : Set T) := P.left.visible P.left_mono A

/-- 定理20.13 の右側の範囲で可視な粗セル。 -/
abbrev coarseCells (A : Set U) := P.right.visible P.right_mono A

/-- 定理20.13 で使う命題16.2 の可視制限の双対。 -/
def compareAt {A : Set T} {B : Set U} (h : Set.MapsTo P.ρ A B) :
    (P.coarseCells B).cochains k ⟶ (P.fineCells A).cochains k :=
  Three.map ((P.cells.visibleMap P.left_mono P.right_mono P.maps h).shortMap k
    (P.compatible.visibleMap P.left_mono P.right_mono P.maps h))

/-- 定理20.13 の支持部分集合に対する比較 u_A。 -/
def u (A : Set U) :
    (P.coarseCells A).cochains k ⟶ (P.fineCells (P.ρ ⁻¹' A)).cochains k :=
  P.compareAt k (Set.mapsTo_preimage P.ρ A)

/-- 定理20.13 の H¹(u_A)。 -/
abbrev one (A : Set U) := (homologyMap (P.u k A) 1).hom

/-- 定理20.13 の安全性。すべての支持部分集合で一次比較が全単射となる条件。 -/
def Safe : Prop := ∀ A : Set U, Function.Bijective (P.one k A)

/-- 定理20.13 の安全性を整数次数の複体の一次コホモロジーの同型として読む。 -/
theorem safe_iff_isIso : P.Safe k ↔ ∀ A : Set U, IsIso (homologyMap (P.u k A) 1) :=
  forall_congr' fun _ => (ConcreteCategory.isIso_iff_bijective _).symm

/-- 定理20.13 の成分の比較。細かい範囲が逆像なら、比較写像は支持比較そのもの。 -/
theorem compareAt_iff {A : Set T} {B : Set U} (h : Set.MapsTo P.ρ A B)
    (e : P.ρ ⁻¹' B = A) :
    Function.Bijective (homologyMap (P.compareAt k h) 1).hom ↔
      Function.Bijective (P.one k B) := by
  subst A
  rfl

end
end Primitive
end SHIGURE.LawSupport
