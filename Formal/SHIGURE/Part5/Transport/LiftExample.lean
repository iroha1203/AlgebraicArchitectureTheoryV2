import Formal.SHIGURE.Part5.Transport.Lift
import Mathlib.Algebra.Ring.Int.Units

/-!
# 定理15.8　像が一点のときの反映と持ち上げ

## Implementation notes

例15.9 の第一例のように像が一点になる準同型を整数の単数群で試す。適合部分群を変えると、同じ観測で反映の成否が変わる。
-/

namespace SHIGURE.Transport.Lifting

namespace Example

/-- 定理15.8 の一次検査で用いる自明な観測。 -/
def trivial : ℤˣ →* ℤˣ := 1

/-- 定理15.8 の保存。任意の入力で値は単位元。 -/
theorem preserved (Γ : Subgroup ℤˣ) : Γ.map trivial ≤ ⊥ := by
  rintro _ ⟨g, _, rfl⟩
  exact Subgroup.one_mem _

/-- 定理15.8 の反映の肯定例。すべての変更を許せば反映が成立する。 -/
theorem reflects : (⊥ : Subgroup ℤˣ).comap trivial = ⊤ := by
  ext
  exact iff_of_true (Subgroup.one_mem (⊥ : Subgroup ℤˣ)) (Subgroup.mem_top _)

/-- 定理15.8 の反映の否定例。−1 が核に入るが単位元とは異なる。 -/
theorem fails : (⊥ : Subgroup ℤˣ).comap trivial ≠ ⊥ := by
  intro h
  have e : (-1 : ℤˣ) ∈ (⊥ : Subgroup ℤˣ).comap trivial :=
    Subgroup.one_mem (⊥ : Subgroup ℤˣ)
  rw [h, Subgroup.mem_bot] at e
  exact (by decide : (-1 : ℤ) ≠ 1) (congrArg (fun u : ℤˣ => (u : ℤ)) e)

/-- 定理15.8 の負の単数による適合持ち上げ。 -/
def negative : Fiber trivial ⊤ 1 := ⟨⟨-1, Subgroup.mem_top _⟩, rfl⟩

/-- §15.5 の制限準同型にもそのまま適用できる。 -/
theorem negative_kernel :
    negative.val ∈ (restricted trivial ⊤ ⊥ (preserved ⊤)).ker := by
  rw [restricted_ker, mem_kernel]
  exact negative.property

end Example

end SHIGURE.Transport.Lifting
