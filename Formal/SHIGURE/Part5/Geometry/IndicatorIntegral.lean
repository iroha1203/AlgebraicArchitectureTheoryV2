import Formal.SHIGURE.Part5.Geometry.IndicatorCycle
import Formal.SHIGURE.Part5.Geometry.JumpIntegral

/-!
# 補題D.2　可視な閉路辺の符号つき一周和と積分

## Implementation notes

定義16.1 の辺関数は頂点順を使う。閉路の進行方向で積分する
`Jump.exists_primitive_iff` に渡すため、`cycleEquiv` で辺を並べて逆向きの値を反転する。
可視頂点の関数は全頂点に零で延長できるので、可視部分が森のときにも
連結成分ごとに根を選ぶ手続きを追加せず、同じ積分判定を使える。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Indicator

variable {r : ℕ} {W : Type*} (a : Source r → W) (Λ : Type*) [CommRing Λ] (i : Value a)

/-- 補題D.2 の全閉路の場合 `p` に、任意の診断係数環で一周和を取る線形写像。
`a` は幾何点での評価値の族、`i` は実現された値を表す。 -/
def period (p : Active a i) : (((diagram a).visible i).E → Λ) →ₗ[Λ] Λ where
  toFun z := ∑ j : Vertex r,
    if j < j + 1 then z (cycleEquiv a i p.1 ⟨j, p.2 j⟩)
    else -z (cycleEquiv a i p.1 ⟨j, p.2 j⟩)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp only [Pi.add_apply, neg_add]
  map_smul' c x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp

/-- 補題D.2 の `period` の座標公式。全辺可視の証人は `p` から得る。 -/
theorem period_apply (p : Active a i) (z : ((diagram a).visible i).E → Λ) :
    period a Λ i p z = ∑ j : Vertex r,
      if j < j + 1 then z (cycleEquiv a i p.1 ⟨j, p.2 j⟩)
      else -z (cycleEquiv a i p.1 ⟨j, p.2 j⟩) := rfl

/-- 補題D.2 の全閉路の場合の全射性。頂点数は `count` で三以上なので、
最初の辺は正向きで、任意の診断係数環の元をここに置ける。 -/
theorem period_surjective (p : Active a i) : Function.Surjective (period a Λ i p) := by
  intro y
  refine ⟨fun e => if ((cycleEquiv a i p.1).symm e).val = 0 then y else 0, ?_⟩
  rw [period_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · have h0 : (0 : Vertex r) < 1 := by
      rw [Fin.lt_def, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by unfold count; omega)]
      decide
    simp [h0]
  · intro j _ hj
    simp [hj]

/-- 補題D.2 の積分のための向きの照合。全支持と異なる場合 `h` に、
頂点順の端点差を閉路の進行方向の差に移す。 -/
private theorem differences_iff (h : i.2.val ≠ a none)
    (z : ((diagram a).visible i).E → Λ) (x : Vertex r → Λ) :
    (∀ e, x (((diagram a).visible i).t e).val - x (((diagram a).visible i).s e).val = z e) ↔
      ∀ j : {j : Vertex r // a (some j) = i.2.val}, x (j.val + 1) - x j.val =
        if j.val < j.val + 1 then z (cycleEquiv a i h j) else -z (cycleEquiv a i h j) := by
  symm
  apply (cycleEquiv a i h).forall_congr
  intro j
  rw [cycleEquiv_t, cycleEquiv_s]
  split
  · rfl
  · rw [← neg_eq_iff_eq_neg, neg_sub]

/-- 補題D.2 の全支持と異なる値における積分判定。任意の診断係数環上で、
全閉路では一周和の核が頂点差の像に一致し、森では全ての辺関数が頂点差になる。 -/
theorem exists_primitive_iff (h : i.2.val ≠ a none) (z : ((diagram a).visible i).E → Λ) :
    (∃ x : ((diagram a).visible i).V → Λ, ∀ e,
      x (((diagram a).visible i).t e) - x (((diagram a).visible i).s e) = z e) ↔
      ∀ p : Active a i, period a Λ i p z = 0 := by
  have integral := Jump.exists_primitive_iff (fun j : Vertex r => a (some j) = i.2.val)
    (fun j => if j.val < j.val + 1 then z (cycleEquiv a i h j) else -z (cycleEquiv a i h j))
  constructor
  · rintro ⟨x, hx⟩ p
    refine integral.mp ⟨Function.extend Subtype.val x 0, ?_⟩ p.2
    apply (differences_iff a Λ i h z _).mp
    intro e
    rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply]
    exact hx e
  · intro hz
    obtain ⟨x, hx⟩ := integral.mpr fun hall => hz ⟨h, hall⟩
    exact ⟨fun v => x v.val, (differences_iff a Λ i h z x).mpr hx⟩

end SHIGURE.Diagnostic.Indicator
