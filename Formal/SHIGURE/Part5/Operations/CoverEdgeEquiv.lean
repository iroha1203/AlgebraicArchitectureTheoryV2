import Formal.SHIGURE.Part5.Operations.CoverEdge

/-!
# 構成16.12　Čech 1-コチェインの辺座標

## Implementation notes

定理12.5 の順序付き単体には空交差も含まれるので、全ての単体と辺を一対一に
対応させることはできない。`onPairs_eq_iff` で非空交差だけに帰着し、各辺の向きに
応じて符号を戻すと、その座標が一意に決まる。頂点順は有限集合で選べる任意の
全順序であり、辺の向きを制約しない。
-/

open SHIGURE.Cech
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) (M : Type u) [AddCommGroup M] [LinearOrder K.V]

/-- 構成16.12 の辺座標を読むための補題。定理12.5 の非空な二重交差での値は
順序付きの両端点によって決まる。 -/
private theorem pair_value_eq (x : Cochains (starCoeff K M) 1) {i j : K.V} (hij : i < j)
    (a : (overlap (star K) (pair hij)).val.Nonempty) (s : Simplex K.V 1)
    (b : (overlap (star K) s).val.Nonempty) (hi : i = s 0) (hj : j = s 1) :
    x (pair hij) ⟨a⟩ = x s ⟨b⟩ := by
  have hs : pair hij = s := by
    ext k
    revert k
    exact Fin.forall_fin_two.mpr ⟨hi, hj⟩
  subst s
  rfl

/-- 構成16.12 の単純性によって辺の両端は異なり、交差は非空である。
`onPairs` の逆を構成するため、加法可換群値の座標を逆向きでは符号反転して読む。 -/
private theorem existsUnique_edge_value (h : Simple K) (x : Cochains (starCoeff K M) 1)
    (e : K.E) :
    ∃! m : M, ∀ (s : Simplex K.V 1) (a : (overlap (star K) s).val.Nonempty),
      (K.s e = s 0 → K.t e = s 1 → m = x s ⟨a⟩) ∧
      (K.s e = s 1 → K.t e = s 0 → -m = x s ⟨a⟩) := by
  rcases lt_or_gt_of_ne (h.distinct e) with he | he
  · have a : (overlap (star K) (pair he)).val.Nonempty := by
      rw [overlap_pair]
      change (star K (K.s e) ∩ star K (K.t e)).Nonempty
      rw [star_inter K h e]
      exact Set.singleton_nonempty _
    refine ⟨x (pair he) ⟨a⟩, ?_, fun _ hm => (hm (pair he) a).1 rfl rfl⟩
    intro s b
    refine ⟨pair_value_eq K M x he a s b, ?_⟩
    intro hs ht
    rw [hs, ht] at he
    exact (he.not_gt (s.strictMono (show (0 : Fin 2) < 1 by decide))).elim
  · have a : (overlap (star K) (pair he)).val.Nonempty := by
      rw [overlap_pair]
      change (star K (K.t e) ∩ star K (K.s e)).Nonempty
      rw [Set.inter_comm, star_inter K h e]
      exact Set.singleton_nonempty _
    refine ⟨-x (pair he) ⟨a⟩, ?_, fun _ hm => neg_eq_iff_eq_neg.mp ((hm (pair he) a).2 rfl rfl)⟩
    intro s b
    constructor <;> intro hs ht
    · rw [hs, ht] at he
      exact (he.not_gt (s.strictMono (show (0 : Fin 2) < 1 by decide))).elim
    · rw [neg_neg]
      exact pair_value_eq K M x he a s b ht hs

/-- §16.5 の 1-コチェインの辺座標が一意に存在することを示す `onPairs` の主補題。
構成16.12 の単純性と共通の加法可換群を使い、頂点順は定理12.5 の添字に使う。 -/
theorem onPairs_bijective (h : Simple K) : Function.Bijective (onPairs K M) := by
  rw [Function.bijective_iff_existsUnique]
  intro x
  have hv := existsUnique_edge_value K M h x
  choose g hg using fun e => (hv e).exists
  refine ⟨g, (onPairs_eq_iff K M h g x).mpr (fun s a e => hg e s a), ?_⟩
  intro f hf
  funext e
  exact (hv e).unique (fun s a => (onPairs_eq_iff K M h f x).mp hf s a e) (hg e)

/-- 構成16.12 の面なし単純グラフで、共通の加法可換群の辺値を定理12.5 の
順序付き Čech 1-コチェインと同定する。全単射性は `onPairs_bijective` から従う。 -/
def edgesEquiv (h : Simple K) : (K.E → M) ≃+ Cochains (starCoeff K M) 1 where
  toEquiv := Equiv.ofBijective (onPairs K M) (onPairs_bijective K M h)
  map_add' := onPairs_add K M h

/-- 構成16.12 の単純グラフに対する `edgesEquiv` の評価補題。
辺の向きと頂点順から符号を決める `onPairs` へ帰着する。 -/
theorem edgesEquiv_apply (h : Simple K) (g : K.E → M) :
    edgesEquiv K M h g = onPairs K M g := rfl

end SHIGURE.Diagnostic.Operation
