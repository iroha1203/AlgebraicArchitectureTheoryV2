import Formal.SHIGURE.Part5.Operations.GraphOffTree
import Formal.SHIGURE.Part5.Operations.ReadCorrection

/-!
# 定理16.13　可視ポテンシャルからの整数補正

## Implementation notes

可視頂点上の有理ポテンシャルを `Function.extend` で零延長し、非橋辺の両端でだけ
元の値を用いる。橋が不可視でも、全域木の和にはその辺の整数値を含める必要がある。
そこで木はラベルごとの可視部分グラフで選ばず、元のグラフの `treeSum` を使う。
関係完全性は得られた座標を実際の操作へ戻す段階で使う。
-/

universe u v w z
namespace SHIGURE.Diagnostic.Operation

/-- 定理16.13 の `int_treeSum_sub_of_nonbridge` を構成16.12 の有向辺に適用する補題。
単純性は構成16.12、非橋辺での等式は定理16.13 の可視性と診断消滅から得る。 -/
theorem int_treeSum_sub_of_edge_potential (K : Cells.{z}) (hk : Simple K)
    (g : K.E → ℤ) (b : K.V → ℚ)
    (hb : ∀ f, ¬ (graph K).IsBridge (ends K f) → (g f : ℚ) = b (K.t f) - b (K.s f))
    (e : K.E) :
    treeSum (graph K) (weight K g) (K.t e) - treeSum (graph K) (weight K g) (K.s e) = g e := by
  refine (int_treeSum_sub_of_nonbridge (graph K) (weight K g) (weight_swap K hk g)
    b ?_ (adjacent K hk e)).trans (weight_forward K hk g e)
  intro x y hxy hnb
  obtain ⟨f, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edge_of_adj K hk hxy
  · rw [weight_forward K hk, hb f hnb]
  · rw [Sym2.eq_swap] at hnb
    rw [weight_reverse K hk, Int.cast_neg, hb f hnb, neg_sub]

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R)

/-- 定理16.13 のラベルごとの整数補正。`treeSum` の端点差は全辺で読取整数に一致する。
単純性とラベル保存は構成16.12、全非橋辺の可視性は定理16.13 の仮定である。
可視ポテンシャルとその差の式は指定された診断類の消滅から `diag_zero_iff` で得る。 -/
theorem treeSum_sub_readout (hk : Simple K) (g : K.E → Moves R)
    (b : Family.C0 P.visible ℚ)
    (hb : ∀ a (f : (P.visible a).E), (readout D R h (g f.val) a : ℚ) =
      b a ((P.visible a).t f) - b a ((P.visible a).s f))
    (hvis : ∀ f : K.E, ¬ (graph K).IsBridge (ends K f) →
      ∀ a : Label D.value, ∃ i : (P.visible a).E, i.val = f)
    (a : Label D.value) (e : K.E) :
    treeSum (graph K) (weight K (fun f => readout D R h (g f) a)) (K.t e) -
      treeSum (graph K) (weight K (fun f => readout D R h (g f) a)) (K.s e) =
      readout D R h (g e) a := by
  let i : (P.visible a).V → K.V := fun x => x.val
  have hi : Function.Injective i := fun _ _ he => Subtype.ext he
  refine int_treeSum_sub_of_edge_potential K hk (fun f => readout D R h (g f) a)
    (Function.extend i (b a) 0) ?_ e
  intro f hnb
  obtain ⟨j, rfl⟩ := hvis f hnb a
  exact (hb a j).trans (congrArg₂ (· - ·)
    (hi.extend_apply (b a) 0 ((P.visible a).t j)).symm
    (hi.extend_apply (b a) 0 ((P.visible a).s j)).symm)

end SHIGURE.Diagnostic.Operation
