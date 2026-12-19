import Formal.SHIGURE.Part5.Diagnostics.TrianglePeriod

/-!
# 構成16.2a　面なし三角形の座標と周期零の原始元

## Implementation notes

定義16.1 の診断係数環 Λ 上で計算する。構成16.2a の一つのラベルが三辺を支える
条件は `label_eq` と `edge` で得られる。可視セルの関数を三成分で表示する線形同値を
使うと、別の座標複体を作らずに `input.complex` 自身の微分の像を計算できる。
原始元の定数分は頂点 0 で固定する。平均値による正規化では 3 での除算が必要になる。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Triangle

variable (Λ : Type*) [CommRing Λ]

/-- 構成16.2a の一次加群の同定。唯一のラベルで可視な三辺を 01、12、20 の順に読む。 -/
def edgeEquiv : Edges Λ ≃ₗ[Λ] (Fin 3 → Λ) where
  toFun z i := z label (edge label i)
  invFun y _ e := y e.val
  left_inv z := by
    funext a
    rw [label_eq a]
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 構成16.2a の `edgeEquiv` の座標公式。可視辺は `edge` で与えられる。 -/
theorem edgeEquiv_apply (z : Edges Λ) (i : Fin 3) :
    edgeEquiv Λ z i = z label (edge label i) := rfl

/-- 構成16.2a の `period` を定義16.1 の診断係数環上の三成分で計算する。 -/
theorem period_eq_sum (z : Edges Λ) :
    period Λ z = edgeEquiv Λ z 0 + edgeEquiv Λ z 1 + edgeEquiv Λ z 2 := rfl

/-- 構成16.2a の原始元を記述する同定。三頂点の可視性は `vertex` で得る。 -/
def vertexEquiv : Family.C0 input.visible Λ ≃ₗ[Λ] (Fin 3 → Λ) where
  toFun x i := x label (vertex label i)
  invFun y _ v := y v.val
  left_inv x := by
    funext a
    rw [label_eq a]
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 構成16.2a の `vertexEquiv` の座標公式。各頂点で唯一のラベルを使う。 -/
theorem vertexEquiv_apply (x : Family.C0 input.visible Λ) (i : Fin 3) :
    vertexEquiv Λ x i = x label (vertex label i) := rfl

/-- 構成16.2a の三辺の向きに従う座標公式。符号は定義16.1 の端点差から従う。 -/
theorem edgeEquiv_d_apply (x : Family.C0 input.visible Λ) (i : Fin 3) :
    edgeEquiv Λ ((input.complex Λ).d 0 1 x) i =
      vertexEquiv Λ x (i + 1) - vertexEquiv Λ x i := by
  rw [edgeEquiv_apply, Input.d_zero]
  rfl

/-- 構成16.2a の三角形で、頂点 0 からの二辺の値を順に加えて作る原始元候補。 -/
def primitive (z : Edges Λ) : Family.C0 input.visible Λ :=
  (vertexEquiv Λ).symm ![0, edgeEquiv Λ z 0, edgeEquiv Λ z 0 + edgeEquiv Λ z 1]

/-- 構成16.2a の `primitive` の頂点値。定義16.1 の任意の一次コチェインに適用できる。 -/
theorem vertexEquiv_primitive (z : Edges Λ) :
    vertexEquiv Λ (primitive Λ z) =
      ![0, edgeEquiv Λ z 0, edgeEquiv Λ z 0 + edgeEquiv Λ z 1] :=
  (vertexEquiv Λ).apply_symm_apply _

/-- 構成16.2a の像の計算に使う復元公式。周期の核への所属条件を辺 20 で使う。 -/
theorem d_primitive (z : Edges Λ) (h : period Λ z = 0) :
    (input.complex Λ).d 0 1 (primitive Λ z) = z := by
  apply (edgeEquiv Λ).injective
  funext i
  rw [edgeEquiv_d_apply, vertexEquiv_primitive]
  fin_cases i
  · exact sub_zero _
  · exact add_sub_cancel_left _ _
  · rw [period_eq_sum] at h
    exact (zero_sub _).trans (neg_eq_of_add_eq_zero_right h)

/-- 構成16.2a の階数と一次コホモロジーの計算。定義16.1 の係数環上で
全ての頂点差を周期の核として特徴づける。 -/
theorem range_d_eq_ker_period :
    LinearMap.range ((input.complex Λ).d 0 1).hom = LinearMap.ker (period Λ) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact period_d Λ x
  · intro h
    exact ⟨primitive Λ z, d_primitive Λ z h⟩

end SHIGURE.Diagnostic.Triangle
