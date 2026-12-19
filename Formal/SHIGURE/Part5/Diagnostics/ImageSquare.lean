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

/-- 構成16.5 の制限候補。制限された各出現に元の出現を対応させる。 -/
structure Keep (P Q : Cells.{u}) where
  /-- 頂点の対応。 -/
  v : P.V → Q.V
  /-- 辺の対応。 -/
  e : P.E → Q.E
  /-- 面の対応。 -/
  f : P.F → Q.F

/-- 構成16.5 でセル対応が始終点と三辺の出現を保つ条件。 -/
structure Keep.Preserves (k : Keep K M) : Prop where
  /-- 始点を保つ。 -/
  s : ∀ a, M.s (k.e a) = k.v (K.s a)
  /-- 終点を保つ。 -/
  t : ∀ a, M.t (k.e a) = k.v (K.t a)
  /-- 最初の辺を保つ。 -/
  first : ∀ x, M.e01 (k.f x) = k.e (K.e01 x)
  /-- 負号の辺を保つ。 -/
  second : ∀ x, M.e02 (k.f x) = k.e (K.e02 x)
  /-- 最後の辺を保つ。 -/
  last : ∀ x, M.e12 (k.f x) = k.e (K.e12 x)

/-- 構成16.5 の宣言制限の候補をなす一対の写像。 -/
structure Square (K M K' M' : Cells.{u}) where
  /-- 細セルの制限。 -/
  i : Keep K K'
  /-- 粗セルの制限。 -/
  j : Keep M M'

/-- 構成16.5 の頂点・辺・面の像および退化を保つための原始条件。 -/
structure Square.Commutes (d : Square K M K' M') (m : CellMap K M) (n : CellMap K' M') : Prop where
  /-- 細側の出現の保存。 -/
  fine : d.i.Preserves
  /-- 粗側の出現の保存。 -/
  coarse : d.j.Preserves
  /-- 頂点像の保存。 -/
  v : ∀ x, n.v (d.i.v x) = d.j.v (m.v x)
  /-- 辺の像と退化の保存。 -/
  e : ∀ a, n.e (d.i.e a) = (m.e a).map d.j.e
  /-- 面の像と退化の保存。 -/
  f : ∀ x, n.f (d.i.f x) = (m.f x).map d.j.f

/-- 構成16.5 の二比較の間の制限。原始条件を満たす正方形に限定する。 -/
abbrev Slice (m : CellMap K M) (n : CellMap K' M') :=
  {d : Square K M K' M' // d.Commutes m n}

namespace Slice
variable (r : Slice m n)

/-- 構成16.5 の細側の制限。 -/
abbrev i := r.val.i

/-- 構成16.5 の粗側の制限。 -/
abbrev j := r.val.j

/-- 構成16.5 の Φ の頂点の対応。 -/
def vertex (c : M.V) (x : OverVertex m c) : OverVertex n (r.j.v c) :=
  ⟨r.i.v x.val,(r.property.v x.val).trans (congrArg r.j.v x.property)⟩

/-- 構成16.5 の Γ の頂点の対応。 -/
def edge (e : M.E) (x : OverEdge m e) : OverEdge n (r.j.e e) :=
  ⟨r.i.e x.val,by rw [r.property.e,x.property]; rfl⟩

/-- 構成16.5 の Ψ の対応。 -/
def face (b : M.F) (x : Psi m b) : Psi n (r.j.f b) :=
  ⟨r.i.f x.val,by rw [r.property.f,x.property]; rfl⟩

/-- 構成16.5 の Γ の辺をなす混在面の対応。 -/
def mixed (e : M.E) (x : OverMixed m e) : OverMixed n (r.j.e e) :=
  ⟨r.i.f x.val,by rw [r.property.f,x.property.1]; rfl,
    by rw [r.property.fine.second,r.property.e,x.property.2]; rfl⟩

end Slice

end SHIGURE.Diagnostic.Image
