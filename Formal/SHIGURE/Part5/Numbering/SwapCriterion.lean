import Formal.SHIGURE.Part5.Numbering.SwapProjector

/-!
# 例D.10・定理16.32　交換加群が二部分に分かれる条件

## Implementation notes

交換加群で一つ目の座標だけが 1 の関数を分解し、両座標の和から 2 の逆元を得る。
これで十分性と必要性に同じ固定部分と反対称部分を使える。係数の可換性は仮定せず、
両側からの積を加法で計算する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Swap

variable (Λ : Type*) [Ring Λ]

/-- 例D.10 の交換作用で固定部分と反対称部分の和が全体なら 2 は単元である。
第16章の末尾で使う必要性。 -/
theorem isUnit_two_of_sup_eq_top
    (h : fixed (exchange Λ) ⊔ anti (exchange Λ) = ⊤) : IsUnit (2 : Λ) := by
  let v : Bool → Λ := fun j => if j then 0 else 1
  have hv : v ∈ fixed (exchange Λ) ⊔ anti (exchange Λ) := by rw [h]; trivial
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hv
  have ha' := (fixed_iff a).mp ha
  have hb' : b true = -b false := congrFun ((mem_anti _ _).mp hb) false
  have h₀ : a false + b false = 1 := congrFun he false
  have h₁ : a true + b true = 0 := congrFun he true
  rw [← ha', hb', ← sub_eq_add_neg, sub_eq_zero] at h₁
  rw [← h₁] at h₀
  exact ⟨⟨2, a false, (two_mul _).trans h₀, (mul_two _).trans h₀⟩, rfl⟩

/-- 例D.10・定理16.32 の二根の交換加群の内部直和条件。幾何の標数条件は不要。 -/
theorem isCompl_exchange_iff :
    IsCompl (fixed (exchange Λ)) (anti (exchange Λ)) ↔ IsUnit (2 : Λ) := by
  constructor
  · exact fun h => isUnit_two_of_sup_eq_top Λ h.sup_eq_top
  · intro h
    letI := h.invertible
    exact isCompl_fixed_anti (exchange Λ) (exchange_involutive Λ)

end SHIGURE.Diagnostic.Swap
