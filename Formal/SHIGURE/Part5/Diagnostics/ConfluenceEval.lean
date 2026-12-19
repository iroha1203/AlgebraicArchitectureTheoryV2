import Formal.SHIGURE.Part5.Diagnostics.ConfluenceRow

/-!
# 命題16.10　交代微分と一頂点による縮約の座標表示

## Implementation notes

増大列の各項を `Row` のまま保ち、`eval` で各次数の座標を零延長する。
これにより削除と挿入を有限集合上で計算でき、次数ごとに添字の証明を運ぶ必要がない。
交代和は右から符号を数えるので、縮約には最大の頂点を選ぶと挿入の符号が正になる。
頂点の選択と挿入を分け、挿入の計算には順序を要求しない。
-/

open Finset
open scoped Classical
noncomputable section
namespace SHIGURE.Diagnostic.Confluence
variable {ι Λ : Type*} [CommRing Λ]

/-- 命題16.10 の `delta` の評価補題。セルを含むブロック集合 C の部分集合では、
交代和の各項が一つ下の次数に属するかどうかを削除前の要素数で判定できる。 -/
theorem eval_delta [LinearOrder ι] {C : Finset ι} {n : ℕ} (z : Row C n Λ)
    (S : Finset ι) (h : S ⊆ C) : eval (delta C n Λ z) S = alt (eval z) S := by
  by_cases hs : S ⊆ C ∧ S.card = n + 1 ∧ C.Nonempty
  · exact eval_index (delta C n Λ z) ⟨S, hs⟩
  rw [eval_eq_zero_of_not_index _ _ hs, alt_eq_sum]
  symm
  refine sum_eq_zero fun i hi => ?_
  have he : ¬ (S.erase i ⊆ C ∧ (S.erase i).card = n ∧ C.Nonempty) := by
    intro he
    exact hs ⟨h, (card_erase_add_one hi).symm.trans (congrArg (· + 1) he.2.1), he.2.2⟩
  rw [eval_eq_zero_of_not_index _ _ he, mul_zero]

variable [DecidableEq ι]

/-- 命題16.10 の一頂点を使う縮約の線形写像。定義16.1 の係数環上で、
指定した頂点が重複するときは零を返し、それ以外は一つ多い交差に制限する。 -/
def contract (C : Finset ι) (n : ℕ) (Λ : Type*) [CommRing Λ] (a : ι) :
    Row C (n+1) Λ →ₗ[Λ] Row C n Λ where
  toFun z S := if a ∈ S.val then 0 else eval z (insert a S.val)
  map_add' z y := by
    funext S
    simp only [Pi.add_apply, eval_add]
    split_ifs <;> simp
  map_smul' r z := by
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply, eval_smul]
    split_ifs <;> simp

/-- 命題16.10 の `contract` の評価補題。セルを含むブロックから頂点 a を選ぶと、
その部分集合 S への挿入も同じセルのブロック集合に収まる。 -/
theorem eval_contract {C : Finset ι} {n : ℕ} (z : Row C (n+1) Λ) (S : Finset ι)
    (h : S ⊆ C) (a : ι) (ha : a ∈ C) :
    eval (contract C n Λ a z) S = if a ∈ S then 0 else eval z (insert a S) := by
  by_cases hs : S.card = n
  · exact eval_index (contract C n Λ a z) ⟨S, h, hs, a, ha⟩
  rw [eval_eq_zero_of_not_index _ _ (fun e => hs e.2.1)]
  split
  · rfl
  · next hmem =>
    rw [eval_eq_zero_of_not_index]
    intro e
    exact hs (Nat.succ.inj ((card_insert_of_notMem hmem).symm.trans e.2.1))

end SHIGURE.Diagnostic.Confluence
