import Formal.SHIGURE.Part5.Operations.GraphSum
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Rat.Defs

/-!
# 定理16.13　非橋辺上のポテンシャルと単純閉路の整数和

## Implementation notes

定理16.13 の診断類が零のとき、各ラベルの有理ポテンシャルは可視頂点で得られる。
これを全頂点に延長しても、辺値との等式を使えるのは可視辺に限られる。
そこで道和の計算には道に現れる辺だけの等式を用い、単純閉路では各辺が非橋辺で
あることを mathlib の橋の特徴付けから導く。ポテンシャル自体の整数性は不要で、
整数から有理数への埋め込みの単射性を道和に適用する。
-/

open SimpleGraph
universe u v

namespace SHIGURE.Diagnostic.Operation

variable {V : Type u} {G : SimpleGraph V} {x y : V}

/-- 定理16.13 で可視辺上のポテンシャル差を相殺する `walkSum` の補題。
辺ごとの等式は道の通る範囲だけでよく、加法可換群は本文の整数・有理数の両方を含む。 -/
theorem walkSum_eq_sub_of_mem_edges {A : Type v} [AddCommGroup A] (w : V → V → A)
    (b : V → A) (p : G.Walk x y) (h : ∀ u v, s(u, v) ∈ p.edges → w u v = b v - b u) :
    walkSum w p = b y - b x := by
  induction p with
  | nil => rw [walkSum_nil, sub_self]
  | @cons a c d hac q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at h
    rw [walkSum_cons, h a c (.inl rfl), ih (fun u v he => h u v (.inr he)),
      sub_add_sub_cancel']

/-- 定理16.13 の可視性を単純閉路上で使うための補題。
非橋性は閉路の単純性と辺の所属から従う。 -/
theorem not_isBridge_of_mem_cycle {p : G.Walk x x} (hp : p.IsCycle) {e : Sym2 V}
    (he : e ∈ p.edges) : ¬ G.IsBridge e :=
  fun hb => (isBridge_iff_mem_and_forall_cycle_notMem.mp hb).2 p hp he

/-- 定理16.13 の単純閉路に対する `walkSum` の相殺。
非橋辺での等式は各ラベルの可視性と診断類の零性から得る。 -/
theorem walkSum_eq_zero_of_isCycle {A : Type v} [AddCommGroup A] (w : V → V → A)
    (b : V → A) (h : ∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v) → w u v = b v - b u)
    {p : G.Walk x x} (hp : p.IsCycle) : walkSum w p = 0 := by
  refine (walkSum_eq_sub_of_mem_edges w b p ?_).trans (sub_self _)
  exact fun u v he => h u v (p.adj_of_mem_edges he) (not_isBridge_of_mem_cycle hp he)

/-- 構成16.12 のラベル座標の有理化を `walkSum` に通す補題。
係数は定理16.13 の整数座標と診断係数である。 -/
theorem intCast_walkSum (w : V → V → ℤ) (p : G.Walk x y) :
    ((walkSum w p : ℤ) : ℚ) = walkSum (fun u v => (w u v : ℚ)) p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [walkSum_cons, Rat.intCast_add, ih, walkSum_cons]

/-- 定理16.13 の全域木による整数補正に渡す単純閉路の整数和。
各非橋辺の整数座標は、可視性と診断類の零性により有理化後に頂点差となる。 -/
theorem int_walkSum_eq_zero_of_isCycle (w : V → V → ℤ) (b : V → ℚ)
    (h : ∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v) → (w u v : ℚ) = b v - b u)
    {p : G.Walk x x} (hp : p.IsCycle) : walkSum w p = 0 := by
  rw [← Rat.intCast_eq_zero_iff, intCast_walkSum]
  exact walkSum_eq_zero_of_isCycle _ b h hp

end SHIGURE.Diagnostic.Operation
