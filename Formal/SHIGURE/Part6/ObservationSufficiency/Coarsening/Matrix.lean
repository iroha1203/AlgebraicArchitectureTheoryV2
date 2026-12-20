import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Cochain
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Elimination

/-!
# 構成20.8　端点差行列から一次の余核の基底へ

## Implementation notes

頂点、辺をそれぞれ番号付けし、有限座標で補題21.24 の体上の消去を使う。
消去で選ぶ列には番号順の影響があるので、基底を一意と見なさず、任意の番号付けに
対して余核の線形同値を証明する。基底元には計算可能な辺関数の代表を与える。
-/

namespace SHIGURE.Coarsening

open Diagnostic Smith Matrix

universe u

/-- 構成20.8 の可視グラフにおける一時的な行・列番号。 -/
structure Numbering (K : Cells.{u}) where
  /-- 可視頂点の個数。 -/
  vertices : ℕ
  /-- 可視辺の個数。 -/
  edges : ℕ
  /-- 列番号と可視頂点の対応。 -/
  v : Fin vertices ≃ K.V
  /-- 行番号と可視辺の対応。 -/
  e : Fin edges ≃ K.E

namespace Numbering

variable {K : Cells.{u}} (b : Numbering K)

/-- 構成20.8 の有理数上の端点差行列。頂点基底の値を終点・始点で引く。 -/
def matrix : Mat ℚ b.edges b.vertices :=
  Matrix.of fun i j => (Pi.single j 1 : Fin b.vertices → ℚ) (b.v.symm (K.t (b.e i))) -
    (Pi.single j 1 : Fin b.vertices → ℚ) (b.v.symm (K.s (b.e i)))

/-- 頂点関数を列番号による座標に移す。 -/
def vertexEquiv : (K.V → ℚ) ≃ₗ[ℚ] (Fin b.vertices → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ b.v

/-- 辺関数を行番号による座標に移す。 -/
def edgeEquiv : (K.E → ℚ) ≃ₗ[ℚ] (Fin b.edges → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ b.e

/-- 構成20.8 の計算で生成した行列は定義16.1 の零次微分の行列表現。 -/
theorem matrix_eq :
    b.matrix = LinearMap.toMatrix'
      (b.edgeEquiv.toLinearMap.comp ((K.d0 ℚ).comp b.vertexEquiv.symm.toLinearMap)) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change _ = K.d0 ℚ (b.vertexEquiv.symm (Pi.single j 1)) (b.e i)
  rw [Cells.d0_apply]
  rfl

/-- 端点差行列の作用は頂点番号を戻してから定義16.1 の微分を取る操作に等しい。 -/
theorem matrix_mulVec (x : Fin b.vertices → ℚ) :
    b.matrix *ᵥ x = b.edgeEquiv (K.d0 ℚ (b.vertexEquiv.symm x)) := by
  rw [matrix_eq, LinearMap.toMatrix'_mulVec]
  rfl

/-- 構成20.8 の消去で得る余核の基底数。 -/
def dimension := b.edges - (fieldForm b.matrix).diag.rank

/-- 構成20.8 の一次の座標。辺関数を行変換して非ピボット行を残す。 -/
def coordinates : (K.E → ℚ) →ₗ[ℚ] (Fin b.dimension → ℚ) :=
  (Elimination.coordinates (fieldForm b.matrix)).comp b.edgeEquiv.toLinearMap

/-- 構成20.8 の一次の基底で与えられた任意の座標から辺関数の代表を復元する。 -/
def representative (z : Fin b.dimension → ℚ) : K.E → ℚ :=
  b.edgeEquiv.symm (Elimination.representative (fieldForm b.matrix) z)

/-- `representative` で復元した代表の座標。 -/
theorem coordinates_representative (z : Fin b.dimension → ℚ) :
    b.coordinates (b.representative z) = z := by
  change Elimination.coordinates _ (b.edgeEquiv (b.edgeEquiv.symm _)) = z
  rw [LinearEquiv.apply_symm_apply, Elimination.coordinates_representative]

/-- 構成20.8 の一次の座標の核はちょうど零次微分の像。 -/
theorem coordinates_zero (z : K.E → ℚ) :
    b.coordinates z = 0 ↔ ∃ x, K.d0 ℚ x = z := by
  change Elimination.coordinates (fieldForm b.matrix) (b.edgeEquiv z) = 0 ↔ _
  rw [Elimination.coordinates_zero]
  constructor
  · rintro ⟨x, hx⟩
    rw [b.matrix_mulVec] at hx
    exact ⟨_, b.edgeEquiv.injective hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨b.vertexEquiv x, by rw [b.matrix_mulVec, LinearEquiv.symm_apply_apply]⟩

/-- 構成20.8 の余核の基底を与える線形同値。標準基底の逆像は
`representative` の標準基底での計算によって得られる。 -/
noncomputable def basisEquiv : Coker K ≃ₗ[ℚ] (Fin b.dimension → ℚ) :=
  let f : Coker K →ₗ[ℚ] (Fin b.dimension → ℚ) :=
    (LinearMap.range (K.d0 ℚ)).liftQ b.coordinates (fun z h => (b.coordinates_zero z).mpr h)
  LinearEquiv.ofBijective f (by
    constructor
    · intro x y h
      obtain ⟨a, rfl⟩ := classOf_surjective K x
      obtain ⟨c, rfl⟩ := classOf_surjective K y
      apply (classOf_eq a c).mpr
      rw [← b.coordinates_zero, map_sub, sub_eq_zero]
      exact h
    · exact fun z => ⟨classOf K (b.representative z), b.coordinates_representative z⟩)

/-- `basisEquiv` は代表を消去座標に送る。 -/
theorem basisEquiv_classOf (z : K.E → ℚ) :
    b.basisEquiv (classOf K z) = b.coordinates z := rfl

/-- `basisEquiv` の逆は計算可能な代表の類を取る。 -/
theorem basisEquiv_symm (z : Fin b.dimension → ℚ) :
    b.basisEquiv.symm z = classOf K (b.representative z) :=
  b.basisEquiv.injective ((b.basisEquiv.apply_symm_apply z).trans
    (b.coordinates_representative z).symm)

/-- 構成20.8 の余核の基底。各列は掃き出しで構成した代表の類である。 -/
noncomputable def basis : Module.Basis (Fin b.dimension) ℚ (Coker K) :=
  (Pi.basisFun ℚ (Fin b.dimension)).map b.basisEquiv.symm

/-- `basis` の各基底元をセル上の代表で計算する。 -/
theorem basis_apply (i : Fin b.dimension) :
    b.basis i = classOf K (b.representative (Pi.single i 1)) := by
  rw [basis, Module.Basis.map_apply, Pi.basisFun_apply, b.basisEquiv_symm]

end Numbering
end SHIGURE.Coarsening
