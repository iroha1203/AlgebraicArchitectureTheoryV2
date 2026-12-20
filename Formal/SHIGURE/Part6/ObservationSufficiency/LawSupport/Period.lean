import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Potential

/-!
# 定理20.14　閉路全体の周期写像

## Implementation notes

可視セルの部分型で a_i と b_i を指定して周期を定義する。
累積和による逆向きの証明と a₀ の一点だけで値を取る代表を組み合わせると、
任意標数で周期が一次の全ての類を分類する。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
universe r
noncomputable section

/-- 定理20.14 の閉路側の全可視グラフ。 -/
abbrev full (k : ℕ) := fine true (Set.univ : Set (C k))

variable {k : ℕ}

/-- 閉路全体の可視辺 a_i。 -/
def first (i : C k) : (full k).E := edgeA i (Set.mem_univ _) (Or.inl rfl)

/-- 閉路全体の可視辺 b_i。 -/
def second (i : C k) : (full k).E := edgeB i true (Set.mem_univ _)

variable (k) (Λ : Type r) [Field Λ]

/-- 定理20.14 の周期。二種の辺の値を一周にわたって加える。 -/
def per : ((full k).E → Λ) →ₗ[Λ] Λ :=
  let eval (e : (full k).E) : ((full k).E → Λ) →ₗ[Λ] Λ := LinearMap.proj e
  ∑ i : C k, (eval (first i) + eval (second i))

/-- 定理20.14 の周期を各辺の値の和として計算する。 -/
theorem per_apply (z : (full k).E → Λ) :
    per k Λ z = ∑ i : C k, (z (first i) + z (second i)) := by
  unfold per
  rw [LinearMap.sum_apply]
  rfl

/-- 端点差の一周和は相殺する。 -/
theorem per_d0 (x : (full k).V → Λ) : per k Λ ((full k).d0 Λ x) = 0 := by
  rw [per_apply]
  refine Eq.trans ?_ (sum_differences (fun i : C k => x (vertexV i true (Set.mem_univ _))))
  apply Finset.sum_congr rfl
  intro i _
  unfold first second
  rw [d_a, d_b, add_comm, sub_add_sub_cancel]

/-- 定理20.14 の周期の核は端点差の像と一致する。 -/
theorem per_zero (z : (full k).E → Λ) : per k Λ z = 0 ↔ ∃ x, (full k).d0 Λ x = z := by
  constructor
  · intro h
    apply potential z
    intro _
    rw [per_apply] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    rw [valueA_eq z i (Set.mem_univ _) (Or.inl rfl), valueB_eq z i (Set.mem_univ _)]
    rfl
  · rintro ⟨x, rfl⟩
    exact per_d0 k Λ x

/-- 定理20.14・例20.15 の a₀ にだけ値を載せる辺関数。 -/
def pulse (c : Λ) (e : (full k).E) : Λ := if e.val.val = (0, false) then c else 0

/-- a_i での一点支持の値。 -/
theorem pulse_first (c : Λ) (i : C k) :
    pulse k Λ c (first i) = if i = 0 then c else 0 := by
  change (if (i, false) = ((0 : C k), false) then c else 0) = _
  simp

/-- b_i での一点支持の値。 -/
theorem pulse_second (c : Λ) (i : C k) : pulse k Λ c (second i) = 0 := by
  change (if (i, true) = ((0 : C k), false) then c else 0) = _
  simp

/-- 定理20.14 の周期は全射。特に値 1 の代表が周期 1 を与える。 -/
theorem per_pulse (c : Λ) : per k Λ (pulse k Λ c) = c := by
  rw [per_apply]
  simp [pulse_first, pulse_second]

end
end SHIGURE.LawSupport.Cycle
