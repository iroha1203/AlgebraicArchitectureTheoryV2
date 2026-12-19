import Formal.SHIGURE.Part5.Transport.MarkedPair
import Mathlib.Data.ZMod.Defs

/-!
# 例15.9 第二例の像で比較を保つ群

## Implementation notes

定義15.7 の Δ の元を左端の 0 で評価する。群の位数だけから同型を選ぶ方法では、
例15.9 の同時交換に対する値を別に同定する必要がある。評価写像ならこの値は計算で得られる。
Karoubi 射の条件と逆射の式から可能な台写像を尽くし、逆写像と積の保存を確認する。
-/

open CategoryTheory CategoryTheory.Idempotents

noncomputable section
namespace SHIGURE.Transport.Normalization.Marked.Triple

/-- 例15.9 第二例の端点の分類。像の自己同型であることから、二つの固定点の像は
異なる固定点であり、残る点 2 の像も決まる。 -/
theorem pair_aut_eq_one_or_exchange (a : Aut pair.point) : a = 1 ∨ a = exchange := by
  let f : Fin 3 → Fin 3 := a.hom.f
  let g : Fin 3 → Fin 3 := a.inv.f
  let p : Fin 3 → Fin 3 := pair.point.p
  have fixed : ∀ i, p (f i) = f i := congrFun (Karoubi.comp_p a.hom)
  have h₂ : f 2 = f 1 := (congrFun (Karoubi.p_comp a.hom) (2 : Fin 3)).symm
  have back : ∀ i, g (f i) = p i :=
    congrFun (congrArg (fun u : pair.point ⟶ pair.point => u.f) a.hom_inv_id)
  have hne : f 0 ≠ f 1 := fun h => (by decide : (0 : Fin 3) ≠ 1)
    ((back 0).symm.trans ((congrArg g h).trans (back 1)))
  have cases₂ : ∀ x y : Fin 3, p x = x → p y = y → x ≠ y →
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by decide
  have cases₃ : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases₂ _ _ (fixed 0) (fixed 1) hne with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · left
    apply Iso.ext
    apply Karoubi.hom_ext
    funext i
    rcases cases₃ i with rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂.trans h₁
  · right
    apply Iso.ext
    apply Karoubi.hom_ext
    funext i
    rcases cases₃ i with rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂.trans h₁

/-- 例15.9 第二例の Δ の分類。定義15.7 の適合条件と `second_id` から左右が一致する。 -/
theorem observed_second_eq_one_or_exchange (δ : observed second) :
    δ = 1 ∨ δ = ⟨(exchange, exchange), exchange_mem⟩ := by
  have h := (mem_observed second _).mp δ.property
  rw [second_id] at h
  have he : δ.val.2 = δ.val.1 :=
    Iso.ext ((Category.id_comp _).symm.trans (h.symm.trans (Category.comp_id _)))
  rcases pair_aut_eq_one_or_exchange δ.val.1 with h₁ | h₁
  · exact Or.inl (Subtype.ext (Prod.ext h₁ (he.trans h₁)))
  · exact Or.inr (Subtype.ext (Prod.ext h₁ (he.trans h₁)))

/-- 例15.9 第二例の主構成。定義15.7 の Δ と加法群 ℤ/2 の同型を、
上の分類から追加仮定なしで構成する。 -/
def observedEquivZMod : observed second ≃* Multiplicative (ZMod 2) where
  toFun δ := Multiplicative.ofAdd
    (((show Fin 3 → Fin 3 from δ.val.1.hom.f) 0).val : ZMod 2)
  invFun z := if z.toAdd = 0 then 1 else ⟨(exchange, exchange), exchange_mem⟩
  left_inv δ := by
    rcases observed_second_eq_one_or_exchange δ with rfl | rfl <;> rfl
  right_inv z := by
    have cases₂ : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have hz : z = 1 ∨ z = Multiplicative.ofAdd 1 := cases₂ z.toAdd
    rcases hz with rfl | rfl <;> rfl
  map_mul' δ ε := by
    rcases observed_second_eq_one_or_exchange δ with rfl | rfl <;>
      rcases observed_second_eq_one_or_exchange ε with rfl | rfl <;> rfl

/-- 例15.9 第二例の同型の計算。両端の交換の適合性は `exchange_mem` で解消済み。 -/
theorem observedEquivZMod_exchange :
    observedEquivZMod ⟨(exchange, exchange), exchange_mem⟩ = Multiplicative.ofAdd 1 := rfl

end SHIGURE.Transport.Normalization.Marked.Triple
