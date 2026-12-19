import Formal.SHIGURE.Part5.Diagnostics.Visible

/-!
# 定理16.22　支持付きセル系の名前の付け替え

## Implementation notes

次数別の全単射に加え、すべての接続と支持を指定する。各自由加群の同型だけでは逆パターンで元のセル表を復元できたかを検査できない。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}

/-- 定理16.22 の復元後の再展開と元の表との支持付き同型。 -/
structure Rename (U : Support K T) (W : Support L T) where
  /-- 頂点の付け替え。 -/
  v : K.V ≃ L.V
  /-- 辺の付け替え。 -/
  e : K.E ≃ L.E
  /-- 面の付け替え。 -/
  f : K.F ≃ L.F
  /-- 始点の一致。 -/
  src : ∀ a, v (K.s a) = L.s (e a)
  /-- 終点の一致。 -/
  tgt : ∀ a, v (K.t a) = L.t (e a)
  /-- 第一の辺の一致。 -/
  first : ∀ g, e (K.e01 g) = L.e01 (f g)
  /-- 第二の辺の一致。 -/
  middle : ∀ g, e (K.e02 g) = L.e02 (f g)
  /-- 第三の辺の一致。 -/
  last : ∀ g, e (K.e12 g) = L.e12 (f g)
  /-- 頂点支持の一致。 -/
  vertex : ∀ x, U.v x = W.v (v x)
  /-- 辺支持の一致。 -/
  edge : ∀ x, U.e x = W.e (e x)
  /-- 面支持の一致。 -/
  face : ∀ x, U.f x = W.f (f x)

/-- 定理16.22 の名前を変えない同型。 -/
def Rename.refl (U : Support K T) : Rename U U where
  v := Equiv.refl _
  e := Equiv.refl _
  f := Equiv.refl _
  src _ := rfl
  tgt _ := rfl
  first _ := rfl
  middle _ := rfl
  last _ := rfl
  vertex _ := rfl
  edge _ := rfl
  face _ := rfl

/-- 定理16.22 の復元に使う同型の逆向き。三辺の位置を入れ替えず戻す。 -/
def Rename.symm (m : Rename U W) : Rename W U where
  v := m.v.symm
  e := m.e.symm
  f := m.f.symm
  src a := m.v.symm_apply_eq.mpr (by rw [m.src,Equiv.apply_symm_apply])
  tgt a := m.v.symm_apply_eq.mpr (by rw [m.tgt,Equiv.apply_symm_apply])
  first a := m.e.symm_apply_eq.mpr (by rw [m.first,Equiv.apply_symm_apply])
  middle a := m.e.symm_apply_eq.mpr (by rw [m.middle,Equiv.apply_symm_apply])
  last a := m.e.symm_apply_eq.mpr (by rw [m.last,Equiv.apply_symm_apply])
  vertex a := by rw [m.vertex,Equiv.apply_symm_apply]
  edge a := by rw [m.edge,Equiv.apply_symm_apply]
  face a := by rw [m.face,Equiv.apply_symm_apply]

/-- 定理16.22 の三辺を位置で指定する。重複した辺の出現を区別する。 -/
def side (K : Cells.{u}) (g : K.F) : Fin 3 → K.E
  | 0 => K.e01 g
  | 1 => K.e02 g
  | 2 => K.e12 g

/-- 定理16.22 の名前の付け替えは三辺の位置を全て保つ。 -/
theorem Rename.side_eq (m : Rename U W) (g : K.F) (i : Fin 3) :
    m.e (side K g i) = side L (m.f g) i := by
  match i with
  | 0 => exact m.first g
  | 1 => exact m.middle g
  | 2 => exact m.last g

end SHIGURE.Diagnostic.Deformation
