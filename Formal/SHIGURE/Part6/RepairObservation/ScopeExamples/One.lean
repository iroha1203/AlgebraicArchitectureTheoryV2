import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Counts

/-!
# 定理21.15 末尾の一変数入力と一つの質問

## Implementation notes

入力 v をそのまま読む一問だけを許す。入力 1 で線形部が零でないときは
空集合で核条件が破れる。一変数で定数項を零とした比較例にも適用する。
-/

namespace SHIGURE.Correction.ScopeExamples

open Module Query.Decision
variable (k : Type*) [Field k] {Y : Type*} [AddCommGroup Y] [Module k Y]

/-- 定理21.15 末尾の一変数入力 v そのものを読む一問。 -/
def readOne (_ : Unit) : Dual k k := LinearMap.id

/-- 一変数の線形部が 1 で非零なら、入力を読む一問を省略できない。 -/
theorem one_iff (B : k →ₗ[k] Y) (h : B 1 ≠ 0) (s : Finset Unit) :
    covers (readOne k) ⊤ B s ↔ () ∈ s := by
  rw [covers_iff]
  constructor
  · intro hs
    by_contra he
    exact h (hs 1 Submodule.mem_top fun j hj => (he (Subsingleton.elim j () ▸ hj)).elim)
  · intro hs n _ hn
    have e : n = 0 := hn () hs
    rw [e, map_zero]

/-- 入力を読む一問のみを許す場合、右辺の線形部が 1 で非零なら最適濃度は 1。 -/
theorem one_min (B : k →ₗ[k] Y) (h : B 1 ≠ 0) :
    minCount (covers (readOne k) ⊤ B) = 1 := by
  apply le_antisymm
  · have hs := minCount_le ((one_iff k B h {()}).mpr (Finset.mem_singleton_self _))
    simpa using hs
  · apply le_minCount
    intro s hs
    have hp := Finset.card_pos.mpr ⟨(), (one_iff k B h s).mp hs⟩
    exact_mod_cast (show 1 ≤ s.card from hp)

/-- 定理21.15 の一変数の比較例。B が恒等、定数項が零なら、入力零は拡大前でも可解。 -/
theorem scalar_origin :
    (fixed (LinearMap.id : k →ₗ[k] k) 0).Solvable 0 :=
  origin_fixed _

/-- 一変数の比較例では、拡大前の可解入力は零に限られる。 -/
theorem scalar_iff (v : k) :
    (fixed (LinearMap.id : k →ₗ[k] k) 0).Solvable v ↔ v = 0 := by
  rw [fixed_iff, zero_add, LinearMap.id_apply]

/-- 一変数の比較例で基準点がある場合、判定は 1 から 0、数値補正はともに 1 となる。 -/
theorem scalar_counts :
    let B := (LinearMap.id : k →ₗ[k] k)
    decideCost (readOne k) (fixed B 0) = 1 ∧
    decideCost (readOne k) (released B 0) = 0 ∧
    numberCost (readOne k) (fixed B 0) = 1 ∧
    numberCost (readOne k) (released B 0) = 1 := by
  have h := one_min k (LinearMap.id : k →ₗ[k] k) one_ne_zero
  exact ⟨(fixed_decision _ _).trans h, released_decision _ _ _,
    (fixed_numerical _ _).trans h, (released_numerical _ _ _).trans h⟩

end SHIGURE.Correction.ScopeExamples
