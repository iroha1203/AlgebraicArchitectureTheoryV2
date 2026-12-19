import Formal.SHIGURE.Part5.Arithmetic.IntegerFrame
import Formal.SHIGURE.Part5.Arithmetic.IntegerLayout

/-!
# 例16.30　許可された辺補正と面の整数座標

## Implementation notes

構成16.28 の座標を実際の補正と結びつけるため、定義11.4 の部分群に
整数を直接送る。辺全体の直積を基底に取ると固定辺の成分まで入るので、
`e` 以外を零で延長する。逆写像は `e` と唯一の面での評価を
それぞれ塔の核の同型 `entry` で整数に戻す。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 の固定平行移動量 `t` に対し、任意の整数補正 `m` を可変辺だけに置く。 -/
private def onEdge (t m : ℤ) : (choice t).C1 := fun d =>
  match d.2.2 with
  | .a | .r => 0
  | .e => entry t d.2.1 m

/-- 例16.30 の一次の整数座標。固定平行移動量 `t` での零条件は `mem_C1_iff` による。 -/
def edgeEquiv (t : ℤ) : ℤ ≃+ design.C1 (choice t) Set.univ where
  toFun m := ⟨onEdge t m, (mem_C1_iff t _).mpr ⟨rfl, rfl⟩⟩
  invFun h := (entry t vertex).symm (h.val (loop .e))
  left_inv m := (entry t vertex).symm_apply_apply m
  right_inv h := by
    obtain ⟨ha, hr⟩ := (mem_C1_iff t _).mp h.property
    apply Subtype.ext
    funext d
    rcases edges d with rfl | rfl | rfl
    · exact ha.symm
    · exact hr.symm
    · exact (entry t vertex).apply_symm_apply (h.val (loop .e))
  map_add' m n := by
    apply Subtype.ext
    funext d
    rcases edges d with rfl | rfl | rfl
    · exact (zero_add _).symm
    · exact (zero_add _).symm
    · exact map_add (entry t vertex) m n

/-- 例16.30 の任意の `t` と補正量 `m` に対する `edgeEquiv` の可変辺での評価。 -/
theorem edgeEquiv_apply (t m : ℤ) :
    (edgeEquiv t m).val (loop .e) = entry t vertex m := rfl

/-- 例16.30 の二次の整数座標。固定平行移動量 `t` での面の自由性は `C2_eq_top` による。 -/
def faceEquiv (t : ℤ) : ℤ ≃+ design.C2 (choice t) where
  toFun m := ⟨fun f => entry t (cells.tgt f) m, by rw [C2_eq_top]; exact AddSubgroup.mem_top _⟩
  invFun z := (entry t vertex).symm (z.val ())
  left_inv m := (entry t vertex).symm_apply_apply m
  right_inv z := by
    apply Subtype.ext
    funext f
    cases f
    exact (entry t vertex).apply_symm_apply (z.val ())
  map_add' m n := Subtype.ext (funext fun f => map_add (entry t (cells.tgt f)) m n)

/-- 例16.30 の固定平行移動量 `t` と整数 `m` に対し、`faceEquiv` を本文の面で評価する。 -/
theorem faceEquiv_apply (t m : ℤ) (f : cells.F) :
    (faceEquiv t m).val f = entry t (cells.tgt f) m := rfl

end SHIGURE.Ariadne.IntegerAffine
