import Formal.SHIGURE.Part5.Operations.CircuitPair
import Formal.SHIGURE.Part5.Operations.CircuitHidden

/-!
# 例16.14　全辺が見えても関係が不足する三角形

## Implementation notes

空関係の二生成元の差を辺 01 に置く。両方の入力を全頂点で支えることで、支持の不足を排除して関係の不足を調べる。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation
namespace Circuit
open Triangle

local notation "R₂" => (fun (_ _ : Unit × Bool) => False)

/-- 例16.14 の同一ラベルの二操作を持つ全支持の三角形。 -/
def doubleInput : Input equalData cells Bool where
  q := id
  surj := Function.surjective_id
  sufficient _ _ _ h := congrArg _ h
  support := Support.generated cells (fun _ => Set.univ)
  mono := Support.generated_mono _

/-- 例16.14 で関係を欠く例の各辺は全ラベルで見える。 -/
theorem double_visible (e : cells.E) (a : Label equalData.value) :
    ∃ f : (doubleInput.visible a).E, f.val = e := by
  obtain ⟨l,w,x,rfl⟩ := a
  exact ⟨⟨e,x,⟨Set.mem_univ _,Set.mem_univ _⟩,rfl⟩,rfl⟩

/-- 例16.14 の二生成元の差を辺 01 に置いた遷移。 -/
def gap (e : cells.E) : Moves R₂ :=
  if (show Fin 3 from e) = 0 then step R₂ ((),false) - step R₂ ((),true) else 0

/-- 例16.14 の第一辺には二生成元の差がある。 -/
theorem gap_zero : gap (0 : Fin 3) = step R₂ ((),false) - step R₂ ((),true) :=
  if_pos rfl

/-- 例16.14 の残る二辺には遷移がない。 -/
theorem gap_off (e : cells.E) (h : e ≠ (0 : Fin 3)) : gap e = 0 :=
  if_neg (show (show Fin 3 from e) ≠ 0 from h)

/-- 例16.14 の実際の閉路和を二つの整数座標で計算する。 -/
theorem gap_cycle :
    ∃ c : (graph cells).Walk (cells.s (0 : Fin 3)) (cells.s (0 : Fin 3)),
      c.IsCycle ∧ pairEquiv (walkSum (weight cells gap) c) = (1,-1) := by
  obtain ⟨c,hc,hs⟩ := exists_isCycle_walkSum_eq_of_single cells triangle_simple
    (0 : Fin 3) gap not_isBridge_zero gap_off
  exact ⟨c,hc,by rw [hs,gap_zero,pairEquiv_difference]⟩

/-- 例16.14 の差を置いた場合、読取後の辺値そのものが零になる。 -/
theorem read_gap : readEdge doubleInput empty_preserves ℚ gap = 0 := by
  funext a e
  rw [readEdge_apply]
  by_cases he : e.val = (0 : Fin 3)
  · rw [he, gap_zero, difference_invisible, Pi.zero_apply, Int.cast_zero]
    rfl
  · rw [gap_off _ he, map_zero, Pi.zero_apply, Int.cast_zero]
    rfl

/-- 例16.14 の関係完全性がない例。全ての辺が可視でも実際の非零類は診断で消える。 -/
theorem gap_failure :
    diag doubleInput empty_preserves ℚ triangle_simple gap 0 = 0 ∧
      obstruction cells R₂ gap 0 ≠ 0 := by
  have hm : mismatch cells R₂ gap 0 = gap := by
    funext e
    simp only [mismatch_coord, Pi.zero_apply, add_zero, sub_zero]
  refine ⟨(diag_zero_iff doubleInput empty_preserves ℚ gap 0 triangle_simple).mpr ⟨0, ?_⟩, ?_⟩
  · intro a e
    rw [hm, ← readEdge_apply doubleInput empty_preserves ℚ, read_gap]
    exact (sub_self _).symm
  · intro hz
    obtain ⟨n,hn⟩ := (edgeClass_zero_iff cells R₂ _).mp hz
    rw [hm] at hn
    exact not_exists_sub_eq_of_single cells triangle_simple (0 : Fin 3) gap
      not_isBridge_zero gap_off (by rw [gap_zero]; exact pair_difference_ne_zero)
      ⟨n,fun e => (diff_apply _ _ _ _).symm.trans (congrFun hn e)⟩

end Circuit

end SHIGURE.Diagnostic.Operation
