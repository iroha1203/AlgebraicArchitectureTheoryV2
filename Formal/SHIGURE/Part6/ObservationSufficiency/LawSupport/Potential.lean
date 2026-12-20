import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Edges
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Sum

/-!
# 定理20.14　可視グラフでの原始元の構成

## Implementation notes

w_i の値を b_i の条件で先に決め、残る条件を v_i の巡回差に帰着する。
見えない辺の値を零で延長しても、a_i のうち一つでも欠けていれば
累積和は一周の条件を課さずに解ける。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
open Classical
universe r
noncomputable section

variable {k : ℕ} {closed : Bool} {A : Set (C k)} {Λ : Type r} [Field Λ]
  (z : (fine closed A).E → Λ)

/-- 定理20.14 の a_i 上の値を不可視な添字へ零で延長する。 -/
def valueA (i : C k) : Λ :=
  if h : i ∈ A ∧ (closed = true ∨ i ≠ 0) then z (edgeA i h.1 h.2) else 0

/-- 定理20.14 の b_i 上の値を不可視な添字へ零で延長する。 -/
def valueB (i : C k) : Λ :=
  if h : i + 1 ∈ A then z (edgeB i closed h) else 0

/-- 可視な a_i では延長前の値を保つ。 -/
theorem valueA_eq (i : C k) (hi : i ∈ A) (h : closed = true ∨ i ≠ 0) :
    valueA z i = z (edgeA i hi h) := dif_pos ⟨hi, h⟩

/-- 可視な b_i では延長前の値を保つ。 -/
theorem valueB_eq (i : C k) (hi : i + 1 ∈ A) :
    valueB z i = z (edgeB i closed hi) := dif_pos hi

/-- 定理20.14 の可視グラフでの原始元。可視な a_i が揃った場合だけ周期の消滅を要する。 -/
theorem potential
    (h : (∀ i : C k, i ∈ A ∧ (closed = true ∨ i ≠ 0)) →
      ∑ i, (valueA z i + valueB z i) = 0) :
    ∃ x, (fine closed A).d0 Λ x = z := by
  obtain ⟨x, hx⟩ := primitive_sum (fun i => i ∈ A ∧ (closed = true ∨ i ≠ 0))
    (fun i => valueA z i + valueB z i) h
  let y (p : C k × Bool) := if p.2 then x (p.1 + 1) - valueB z p.1 else x p.1
  refine ⟨fun v => y v.val, ?_⟩
  funext e
  rcases visible_cases e with ⟨i, hi, he, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [d_a]
    change x (i + 1) - valueB z i - x i = _
    rw [sub_right_comm, hx i ⟨hi, he⟩, add_sub_cancel_right, valueA_eq z i hi he]
  · rw [d_b]
    change x (i + 1) - (x (i + 1) - valueB z i) = _
    rw [sub_sub_cancel, valueB_eq z i hi]

end
end SHIGURE.LawSupport.Cycle
