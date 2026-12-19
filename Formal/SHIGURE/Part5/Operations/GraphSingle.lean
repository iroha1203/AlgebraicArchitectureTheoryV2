import Formal.SHIGURE.Part5.Operations.GraphWeight
import Formal.SHIGURE.Part5.Operations.GraphCycleSum

/-!
# 定理16.13　非橋辺一つに置いた不一致の閉路和

## Implementation notes

本文の反例の和は閉路の向きにより符号が変わる。指定辺を正向きに通り、
その辺を避けて始点へ戻る道を選ぶと、和は元の辺値に一致する。
戻り道を単純化しても使う辺は増えない。ラベルの整数座標と例16.14 の
生成元の差を同じ計算で扱うため、係数は任意の加法可換群とする。
-/

open SimpleGraph
universe u v

namespace SHIGURE.Diagnostic.Operation

variable (K : Cells.{u}) (h : Simple K) (e : K.E) {A : Type v} [AddCommGroup A]
  (g : K.E → A)
include h

/-- 定理16.13 の反例で使う `walkSum` の補題。構成16.12 の単純グラフで
指定辺以外の値を零とすれば、その辺を避ける道の各項は両向きとも零になる。 -/
theorem walkSum_eq_zero_of_single_notMem (hg : ∀ f, f ≠ e → g f = 0)
    {x y : K.V} (p : (graph K).Walk x y) (hp : ends K e ∉ p.edges) :
    walkSum (weight K g) p = 0 := by
  have hzero (f : K.E) (hf : ends K f ∈ p.edges) : g f = 0 :=
    hg f (fun he => hp (he ▸ hf))
  refine (walkSum_eq_sub_of_mem_edges _ (fun _ => 0) p ?_).trans (sub_self _)
  intro a b hab
  obtain ⟨f, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edge_of_adj K h (p.adj_of_mem_edges hab)
  · rw [weight_forward K h, hzero f hab, sub_self]
  · rw [Sym2.eq_swap] at hab
    rw [weight_reverse K h, hzero f hab, neg_zero, sub_self]

/-- 定理16.13 の非橋辺可視性の必要性に使う単純閉路。
構成16.12 の単純性と本文の非橋性から、指定辺だけに置いた値を閉路和として回収する。 -/
theorem exists_isCycle_walkSum_eq_of_single (he : ¬ (graph K).IsBridge (ends K e))
    (hg : ∀ f, f ≠ e → g f = 0) :
    ∃ p : (graph K).Walk (K.s e) (K.s e), p.IsCycle ∧ walkSum (weight K g) p = g e := by
  classical
  have ha := adjacent K h e
  have havoid : ¬ ∀ q : (graph K).Walk (K.t e) (K.s e), ends K e ∈ q.edges := by
    intro hall
    apply he
    rw [ends, Sym2.eq_swap, isBridge_iff_adj_and_forall_walk_mem_edges]
    exact ⟨ha.symm, fun q => by rw [Sym2.eq_swap]; exact hall q⟩
  obtain ⟨q, hq⟩ := not_forall.mp havoid
  have hpath : ends K e ∉ q.toPath.val.edges := fun hm => hq (q.edges_toPath_subset hm)
  refine ⟨.cons ha q.toPath.val, q.toPath.cons_isCycle ha hpath, ?_⟩
  rw [walkSum_cons, weight_forward K h, walkSum_eq_zero_of_single_notMem K h e g hg _ hpath,
    add_zero]

/-- 定理16.13 の反例の非零性。本文で非橋辺に置く整数の 1、または例16.14 の
生成元の非零な差が閉路和に残るので、構成16.12 の頂点補正では消せない。 -/
theorem not_exists_sub_eq_of_single (he : ¬ (graph K).IsBridge (ends K e))
    (hg : ∀ f, f ≠ e → g f = 0) (hne : g e ≠ 0) :
    ¬ ∃ n : K.V → A, ∀ f, n (K.t f) - n (K.s f) = g f := by
  rintro ⟨n, hn⟩
  obtain ⟨p, hp, hs⟩ := exists_isCycle_walkSum_eq_of_single K h e g he hg
  apply hne
  rw [← hs]
  refine walkSum_eq_zero_of_isCycle _ n ?_ hp
  intro a b hab _
  obtain ⟨f, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edge_of_adj K h hab
  · rw [weight_forward K h, hn]
  · rw [weight_reverse K h, ← hn, neg_sub]

end SHIGURE.Diagnostic.Operation
