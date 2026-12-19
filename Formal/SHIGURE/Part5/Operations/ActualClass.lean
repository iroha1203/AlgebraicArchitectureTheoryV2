import Formal.SHIGURE.Part5.Operations.Mismatch

/-!
# 構成16.12　実際の障害の不変性と遷移の整合

## Implementation notes

面のないグラフではすべての辺値が閉じているので、`closed` と定義16.1 の
`classOf` を合成し、複体 `actual` の一次コホモロジーへの整数線形写像を得る。
商を別に作ると診断比較に同型を介する必要があるため、比較の始域をそのまま使う。
状態の補正では遷移を固定し、原点の変更では同じ状態と遷移を新しい座標に移す。
グラフの単純性は頂点対の遷移を個々の辺に読み戻す箇所で使う。
-/

universe u z
noncomputable section
namespace SHIGURE.Diagnostic.Operation

variable {S L : Type u} (K : Cells.{z}) (R : L × S → L × S → Prop)

/-- 構成16.12 の原始関係から得た辺値を実際の類へ送る線形写像。
閉性は `actual_d_one` から `closed` が与える。 -/
def toEdgeClass : (K.E → Moves R) →ₗ[ℤ] (actual K R).homology 1 :=
  let lift : (K.E → Moves R) →ₗ[ℤ] LinearMap.ker ((actual K R).d 1 2).hom :=
    { toFun := closed K R
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  (classOf (actual K R) 1).comp lift

/-- 構成16.12 の `toEdgeClass` の評価を、任意の辺値の `edgeClass` に戻す。 -/
theorem toEdgeClass_apply (g : K.E → Moves R) :
    toEdgeClass K R g = edgeClass K R g := rfl

/-- 構成16.12 の `toEdgeClass` の API。定義16.1 の `classOf_surjective` が与える
閉元の辺座標から、実際の一次コホモロジーの各類を復元する。 -/
theorem toEdgeClass_surjective : Function.Surjective (toEdgeClass K R) := by
  intro c
  obtain ⟨g, hg⟩ := classOf_surjective (actual K R) 1 c
  exact ⟨g.val, hg⟩

variable (ξ : K.E → Moves R) (p : K.V → Moves R)

/-- 構成16.12 の状態変更に対する不変性。任意の頂点補正による差は微分の像に入る。 -/
theorem obstruction_add (n : K.V → Moves R) :
    obstruction K R ξ (p + n) = obstruction K R ξ p := by
  change toEdgeClass K R (mismatch K R ξ (p + n)) = toEdgeClass K R (mismatch K R ξ p)
  rw [mismatch_add, map_sub, toEdgeClass_apply K R (diff K R n),
    (edgeClass_zero_iff K R _).mpr ⟨n, rfl⟩, sub_zero]

/-- 構成16.12 の `mismatch` の API。各頂点の原点を `n` だけ移すと遷移の並進量は
`ξ - diff K R n` となり、同じ局所状態での不一致は辺ごとに一致する。 -/
theorem mismatch_changeOrigin (n : K.V → Moves R) :
    mismatch K R (ξ - diff K R n) (p - n) = mismatch K R ξ p := by
  funext e
  simp only [mismatch_coord, Pi.sub_apply, diff_apply]
  abel

/-- 構成16.12 の指定障害は局所 torsor の原点を任意に取り替えても保存される。 -/
theorem obstruction_changeOrigin (n : K.V → Moves R) :
    obstruction K R (ξ - diff K R n) (p - n) = obstruction K R ξ p := by
  exact congrArg (edgeClass K R) (mismatch_changeOrigin K R ξ p n)

/-- 構成16.12 の補正の判定。本文の単純グラフで、指定した頂点補正が
不一致を消す条件を、補正後の局所状態に対する全辺の遷移式で表す。 -/
theorem diff_eq_mismatch_iff (h : Simple K) (n : K.V → Moves R) :
    diff K R n = mismatch K R ξ p ↔
      ∀ e, transition K R ξ (K.s e) (K.t e) ((p + n) (K.s e)) = (p + n) (K.t e) := by
  rw [eq_comm, ← sub_eq_zero, ← mismatch_add, funext_iff]
  simp only [Pi.zero_apply, mismatch_apply K R ξ (p + n) h, sub_eq_zero]

/-- 構成16.12 の主張。面なし有限単純グラフで、指定障害の消滅は
実際の全遷移を満たす頂点補正の存在と同値である。 -/
theorem obstruction_zero_iff (h : Simple K) :
    obstruction K R ξ p = 0 ↔
      ∃ n, ∀ e, transition K R ξ (K.s e) (K.t e) ((p + n) (K.s e)) = (p + n) (K.t e) := by
  rw [obstruction_eq_edgeClass, edgeClass_zero_iff]
  exact exists_congr (diff_eq_mismatch_iff K R ξ p h)

end SHIGURE.Diagnostic.Operation
