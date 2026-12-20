import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.One
import Mathlib.LinearAlgebra.Prod

/-!
# 定理21.15 末尾の第二の反例　定数項が作る全入力の不能

## Implementation notes

入力作用素は第二成分への包含、定数項は第一成分の単位ベクトルとする。
第一成分の値 1 が拡大前の全入力を不能にし、拡大後には第二成分を読み取る
必要がある。可解な基準入力を持たない側には定理21.6 の全不能の場合を使う。
-/

namespace SHIGURE.Correction.ScopeExamples

open Module Query.Decision
variable (k : Type*) [Field k]

/-- 定理21.15 の第二の反例での線形部 v ↦ (0,v)。 -/
def second : k →ₗ[k] k × k := LinearMap.inr k k k

/-- 定理21.15 の第二の反例の定数項。 -/
def offset : k × k := (1, 0)

/-- 第二の反例の右辺は拡大前後とも (1,v)。 -/
theorem offset_rhs (v : k) :
    (fixed (second k) (offset k)).rhs v = (1, v) ∧
      (released (second k) (offset k)).rhs v = (1, v) := by
  have he : offset k + second k v = (1, v) := Prod.ext (add_zero 1) (zero_add v)
  exact ⟨he, he⟩

/-- 第二の反例では拡大前の全入力が不能。 -/
theorem offset_impossible (v : k) : ¬ (fixed (second k) (offset k)).Solvable v := by
  intro h
  have he := (fixed_iff _ _ _).mp h
  exact one_ne_zero (show (1 : k) = 0 from congrArg Prod.fst ((offset_rhs k v).1.symm.trans he))

/-- 拡大後は (1,v) が唯一の補正。 -/
theorem offset_output (v : k) (h : k × k) :
    (released (second k) (offset k)).Valid v (some h) ↔ h = (1, v) := by
  rw [valid_some, (offset_rhs k v).2]
  rfl

/-- 第二の反例で、候補によらず拡大前の判定・数値補正の両方が零回。 -/
theorem before_counts {J : Type*} (q : J → Dual k k) :
    decideCost q (fixed (second k) (offset k)) = 0 ∧
      numberCost q (fixed (second k) (offset k)) = 0 :=
  (fixed (second k) (offset k)).impossible_counts (F := Set.univ) q
    (fun v => offset_impossible k v.val)

/-- 線形部は入力を第二成分にそのまま記録するので単射。 -/
theorem second_injective : Function.Injective (second k) :=
  fun _ _ h => congrArg Prod.snd h

/-- 定理21.15 末尾 (b)。入力を読む一問に対して、判定は 0 のまま、数値補正は 0 から 1。 -/
theorem offset_counts :
    let q := readOne k
    let B := second k
    let b := offset k
    decideCost q (fixed B b) = 0 ∧ decideCost q (released B b) = 0 ∧
    numberCost q (fixed B b) = 0 ∧ numberCost q (released B b) = 1 := by
  have h := (second_injective k).ne one_ne_zero
  rw [map_zero] at h
  obtain ⟨hd, hn⟩ := before_counts k (readOne k)
  exact ⟨hd, released_decision _ _ _, hn,
    (released_numerical _ _ _).trans (one_min k (second k) h)⟩

end SHIGURE.Correction.ScopeExamples
