import Formal.SHIGURE.Part5.Diagnostics.ImageMaps

/-!
# 構成16.5　セルと退化を保つ制限

## Implementation notes

制限されたセルを元のセルへ写す向きを取る。細側と粗側でのセルの写像が、端点、各辺の位置、退化の有無を保つことを原始条件とする。係数の可換性は別に導く。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M K' M' : Cells.{u}} {m : CellMap K M} {n : CellMap K' M'}

/-- 構成16.5 のセルを保つ制限。制限された各出現に元の出現を対応させる。 -/
structure Keep (P Q : Cells.{u}) where
  /-- 頂点の対応。 -/
  v : P.V → Q.V
  /-- 辺の対応。 -/
  e : P.E → Q.E
  /-- 面の対応。 -/
  f : P.F → Q.F
  /-- 始点を保つ。 -/
  s : ∀ a, Q.s (e a) = v (P.s a)
  /-- 終点を保つ。 -/
  t : ∀ a, Q.t (e a) = v (P.t a)
  /-- 最初の辺を保つ。 -/
  first : ∀ x, Q.e01 (f x) = e (P.e01 x)
  /-- 負号の辺を保つ。 -/
  second : ∀ x, Q.e02 (f x) = e (P.e02 x)
  /-- 最後の辺を保つ。 -/
  last : ∀ x, Q.e12 (f x) = e (P.e12 x)

/-- 構成16.5 の宣言制限で得る二比較の関係。辺と面は退化も保つ。 -/
structure Slice (m : CellMap K M) (n : CellMap K' M') where
  /-- 細セルの制限。 -/
  i : Keep K K'
  /-- 粗セルの制限。 -/
  j : Keep M M'
  /-- 頂点像の保存。 -/
  v : ∀ x, n.v (i.v x) = j.v (m.v x)
  /-- 辺の像と退化の保存。 -/
  e : ∀ a, n.e (i.e a) = (m.e a).map j.e
  /-- 面の像と退化の保存。 -/
  f : ∀ x, n.f (i.f x) = (m.f x).map j.f

namespace Slice
variable (r : Slice m n)

/-- 構成16.5 の Φ の頂点の対応。 -/
def vertex (c : M.V) (x : OverVertex m c) : OverVertex n (r.j.v c) :=
  ⟨r.i.v x.val,(r.v x.val).trans (congrArg r.j.v x.property)⟩

/-- 構成16.5 の Γ の頂点の対応。 -/
def edge (e : M.E) (x : OverEdge m e) : OverEdge n (r.j.e e) :=
  ⟨r.i.e x.val,by rw [r.e,x.property]; rfl⟩

/-- 構成16.5 の Ψ の対応。 -/
def face (b : M.F) (x : Psi m b) : Psi n (r.j.f b) :=
  ⟨r.i.f x.val,by rw [r.f,x.property]; rfl⟩

/-- 構成16.5 の Γ の辺をなす混在面の対応。 -/
def mixed (e : M.E) (x : OverMixed m e) : OverMixed n (r.j.e e) :=
  ⟨r.i.f x.val,by rw [r.f,x.property.1]; rfl,
    by rw [r.i.second,r.e,x.property.2]; rfl⟩

end Slice

end SHIGURE.Diagnostic.Image
