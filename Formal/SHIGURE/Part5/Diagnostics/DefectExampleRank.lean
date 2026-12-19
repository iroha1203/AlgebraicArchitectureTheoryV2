import Formal.SHIGURE.Part5.Diagnostics.DefectExample

/-!
# 例16.4　欠損の次元対と合成からの逆推論の反例

## Implementation notes

例16.4 の両端の零空間と中項の有理数体を固定する。各欠損と相殺の階数を同じ
`source` と `target` で計算し、六項列の次元等式から独立に完全な相殺を確かめる。
-/

namespace SHIGURE.Diagnostic.Defect.Example

/-- 例16.4 の前段の欠損。零空間の核は自明で、余核の次元は `target` から得る。 -/
theorem defect_first : defect first = (0, 1) :=
  Prod.ext Module.finrank_zero_of_subsingleton (target.finrank_eq.trans (Module.finrank_self ℚ))

/-- 例16.4 の後段の欠損。核の次元は `source` から得て、零空間の商は自明となる。 -/
theorem defect_last : defect last = (1, 0) :=
  Prod.ext (source.finrank_eq.symm.trans (Module.finrank_self ℚ)) Module.finrank_zero_of_subsingleton

/-- 例16.4 の合成の欠損。両端が零空間なので核と余核はともに自明となる。 -/
theorem defect_comp : defect (last.comp first) = (0, 0) :=
  Prod.ext Module.finrank_zero_of_subsingleton Module.finrank_zero_of_subsingleton

/-- 例16.4 の相殺の階数。`cancel_id` から全射性を導き、有理数体の次元を使う。 -/
theorem rank_eq_one : rank first last = 1 := by
  have hs : Function.Surjective (cancel first last) := by
    intro y
    exact ⟨source (target y), target.injective (LinearMap.congr_fun cancel_id (target y))⟩
  rw [rank, LinearMap.range_eq_top.mpr hs, finrank_top, target.finrank_eq, Module.finrank_self]

/-- 例16.4 の反例。中項の有理数 1 を用い、合成のみが全単射であることを示す。 -/
theorem bijective_comp_and_neither_bijective :
    Function.Bijective (last.comp first) ∧ ¬ Function.Bijective first ∧
      ¬ Function.Bijective last := by
  refine ⟨Function.bijective_of_subsingleton _, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := h.2 1
    exact zero_ne_one hx
  · intro h
    exact zero_ne_one (h.1 (show last 0 = last 1 from rfl))

/-- 例16.4 の反例。三つの次元対の計算により、合成の欠損だけが零となる。 -/
theorem defect_comp_zero_and_neither_zero :
    defect (last.comp first) = (0, 0) ∧ defect first ≠ (0, 0) ∧ defect last ≠ (0, 0) := by
  rw [defect_comp, defect_first, defect_last]
  decide

end SHIGURE.Diagnostic.Defect.Example
