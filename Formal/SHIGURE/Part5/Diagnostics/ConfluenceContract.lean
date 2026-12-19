import Formal.SHIGURE.Part5.Diagnostics.ConfluenceSign
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceEval

/-!
# 命題16.10　有限 Mayer–Vietoris 交代複体の縮約

## Implementation notes

セルを含むブロックの最大元を選ぶと、右から数える交代和でその頂点を除く項は
係数 1 を持つ。任意の頂点を選んで挿入位置の符号を補正する手続きを省ける。
和集合の項は次数 0 に置いたので、そこでの縮約恒等式は増大写像の左逆として示す。
-/

open Finset
namespace SHIGURE.Diagnostic.Confluence

variable {ι Λ : Type*} [LinearOrder ι] [CommRing Λ]

/-- 命題16.10 の `contract` の座標補題。セルを含むブロック集合 C の最大元が
交差 S に現れるとき、その元を除く項だけが縮約後の交代和に寄与する。 -/
private theorem alt_contract_of_mem_max {C : Finset ι} {n : ℕ} (hc : C.Nonempty)
    (z : Row C (n+1) Λ) (S : Finset ι) (h : S ⊆ C) (ha : C.max' hc ∈ S) :
    alt (eval (contract C n Λ (C.max' hc) z)) S = eval z S := by
  have htop : S.filter (C.max' hc < ·) = ∅ :=
    filter_eq_empty_iff.mpr fun i hi => (C.le_max' i (h hi)).not_gt
  rw [alt_eq_sum, sum_eq_single (C.max' hc)]
  · rw [htop, card_empty, pow_zero, one_mul,
      eval_contract z _ ((erase_subset _ _).trans h) _ (C.max'_mem hc),
      if_neg (notMem_erase _ _), insert_erase ha]
  · intro i _ hi
    rw [eval_contract z _ ((erase_subset _ _).trans h) _ (C.max'_mem hc),
      if_pos (mem_erase.mpr ⟨hi.symm, ha⟩), mul_zero]
  · exact fun hm => (hm ha).elim

/-- 命題16.10 の一セルの増大列の正次数での縮約恒等式。定義16.1 の係数環を使い、
和集合に属するセルの非空なブロック集合 C から最大元を選ぶ。 -/
theorem delta_contract_add_contract_delta {C : Finset ι} {n : ℕ} (hc : C.Nonempty)
    (z : Row C (n+1) Λ) :
    delta C n Λ (contract C n Λ (C.max' hc) z) +
      contract C (n+1) Λ (C.max' hc) (delta C (n+1) Λ z) = z := by
  funext S
  have h := S.property.1
  have ha := C.max'_mem hc
  rw [Pi.add_apply, ← eval_index (delta _ _ _ _) S, ← eval_index (contract _ _ _ _ _) S,
    ← eval_index z S, eval_delta _ _ h, eval_contract _ _ h _ ha]
  by_cases hm : C.max' hc ∈ S.val
  · rw [if_pos hm, add_zero, alt_contract_of_mem_max hc z _ h hm]
  have hlt : ∀ i ∈ S.val, i < C.max' hc :=
    fun i hi => lt_of_le_of_ne (C.le_max' i (h hi)) (fun e => hm (e ▸ hi))
  rw [if_neg hm, eval_delta _ _ (insert_subset ha h), alt_insert_max _ _ _ hlt]
  have e : alt (eval (contract C n Λ (C.max' hc) z)) S.val =
      alt (fun T => eval z (insert (C.max' hc) T)) S.val := by
    refine sum_congr rfl fun i _ => ?_
    rw [eval_contract z _ ((erase_subset _ _).trans h) _ ha,
      if_neg (fun he => hm (mem_of_mem_erase he))]
  rw [e, add_sub_cancel]

/-- 命題16.10 の増大写像に対する `contract` の左逆公式。和集合のセルでは
ブロック集合 C が非空で、次数 0 の空交差に最大元を挿入できる。 -/
theorem contract_delta_zero {C : Finset ι} (hc : C.Nonempty) (z : Row C 0 Λ) :
    contract C 0 Λ (C.max' hc) (delta C 0 Λ z) = z := by
  funext S
  have h := S.property.1
  have ha := C.max'_mem hc
  rw [← eval_index (contract _ _ _ _ _) S, ← eval_index z S,
    eval_contract _ _ h _ ha, eval_delta _ _ (insert_subset ha h),
    card_eq_zero.mp S.property.2.1, if_neg (notMem_empty _),
    alt_insert_max _ _ _ (by simp)]
  rw [alt_empty, sub_zero]

end SHIGURE.Diagnostic.Confluence
