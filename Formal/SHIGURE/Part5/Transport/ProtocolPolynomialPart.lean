import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialBounds

/-!
# 構成14.10b　一段の記録と線形な比較

## Implementation notes

状態写像と両端の操作の型を検査した上で、全ての比較から両方向が線形なものを取る。
印を運ぶ式と観測を保つ正方形は共通の比較のデータに含まれる。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ Carrier X}
    {P : Carrier X ⥤ Type u} {Q : Carrier Y ⥤ Type u}
open Carrier

/-- 次数と線形性を指定した一段階。 -/
@[ext] structure Part (d : Bounds V) (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u) where
  /-- Law をまだ課さない一段の記録。 -/
  val : Step O P
  /-- 生成辺と観測の次数、状態写像の線形性。 -/
  typed : Typed d val

namespace Part
variable {d : Bounds V} {x y z : Part d O P}

/-- 構造同型の順逆両方向を加群層上の線形写像に限る。 -/
structure Hom (x y : Part d O P) where
  /-- 印を運ぶ両端の同型と状態写像の可換式。 -/
  val : x.val ⟶ y.val
  /-- 始域の線形性。 -/
  src : ∀ a, linearMaps X (val.left.hom.app a)
  /-- 始域の逆写像の線形性。 -/
  srcInv : ∀ a, linearMaps X (val.left.inv.app a)
  /-- 終域の線形性。 -/
  dst : ∀ a, linearMaps X (val.right.hom.app a)
  /-- 終域の逆写像の線形性。 -/
  dstInv : ∀ a, linearMaps X (val.right.inv.app a)

/-- 線形写像は全テスト上の作用で定まる。 -/
@[ext] theorem Hom.ext {f g : Hom x y} (h : f.val = g.val) : f = g := by
  cases f
  cases g
  congr

/-- 同一の印と恒等同型による比較。 -/
def identity (x : Part d O P) : Hom x x :=
  ⟨𝟙 _,fun _ => (linearMaps X).id_mem _,fun _ => (linearMaps X).id_mem _,
    fun _ => (linearMaps X).id_mem _,fun _ => (linearMaps X).id_mem _⟩

/-- 線形な比較を合成する。 -/
def comp (f : Hom x y) (g : Hom y z) : Hom x z :=
  ⟨f.val ≫ g.val,fun a => (linearMaps X).comp_mem _ _ (f.src a) (g.src a),
    fun a => (linearMaps X).comp_mem _ _ (g.srcInv a) (f.srcInv a),
    fun a => (linearMaps X).comp_mem _ _ (f.dst a) (g.dst a),
    fun a => (linearMaps X).comp_mem _ _ (g.dstInv a) (f.dstInv a)⟩

/-- 順逆を交換する。 -/
def reverse (f : Hom x y) : Hom y x :=
  ⟨Groupoid.inv f.val,f.srcInv,f.src,f.dstInv,f.dst⟩

/-- 全ての線形な構造同型を持つ一段階の記録の亜群。 -/
instance groupoid : Groupoid (Part d O P) where
  Hom := Hom
  id := identity
  comp := comp
  inv := reverse
  id_comp f := Hom.ext (Category.id_comp f.val)
  comp_id f := Hom.ext (Category.comp_id f.val)
  assoc f g h := Hom.ext (Category.assoc f.val g.val h.val)
  inv_comp f := Hom.ext (Groupoid.inv_comp f.val)
  comp_inv f := Hom.ext (Groupoid.comp_inv f.val)

/-- 印付き比較の共通計算へ渡す関手。 -/
def forget (d : Bounds V) (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u) :
    Part d O P ⥤ Step O P where
  obj := Part.val
  map f := f.val

end Part

end SHIGURE.Transport.Execution.Marked.Poly
