import Formal.SHIGURE.Part5.Operations.PrimitiveInjective
import Formal.SHIGURE.Part5.Operations.GraphPotential

/-!
# 定理16.13　成分の根で消える整数補正

## Implementation notes

ラベルの全ての座標で同じ全域森を使い、読取射の逆で一つの補正に戻す。可視性は差を計算するときに初めて使う。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R) (hc : Complete D R)

/-- 定理16.13 の全域木による補正。構成16.12 の読取射を関係完全性で反転する。 -/
def correction (g : K.E → Moves R) (x : K.V) : Moves R :=
  letI := P.finite_labels
  (readEquiv D R h hc).symm fun a => treeSum (graph K) (weight K (fun f => readout D R h (g f) a)) x

/-- 定理16.13 の補正の各整数成分は根からの道和である。 -/
theorem correction_apply (g : K.E → Moves R) (x : K.V) (a : Label D.value) :
    readout D R h (correction P h hc g x) a =
      treeSum (graph K) (weight K (fun f => readout D R h (g f) a)) x := by
  letI := P.finite_labels
  rw [correction, readout_symm]

/-- 定理16.13 で各根の補正は零。 -/
theorem correction_root (g : K.E → Moves R) (v : K.V) :
    correction P h hc g (root (graph K) v) = 0 := by
  letI := P.finite_labels
  apply (readout_injective_iff D R h).mpr hc
  funext a
  rw [correction_apply,treeSum_root,map_zero,Pi.zero_apply]

/-- 定理16.13 の診断消滅から、実際の不一致を消す整数補正を構成する。 -/
theorem diff_correction (hk : Simple K)
    (hvis : ∀ f : K.E, ¬ (graph K).IsBridge (ends K f) →
      ∀ a : Label D.value, ∃ i : (P.visible a).E, i.val = f)
    (ξ : K.E → Moves R) (p : K.V → Moves R) (hd : diag P h ℚ hk ξ p = 0) :
    diff K R (correction P h hc (mismatch K R ξ p)) = mismatch K R ξ p := by
  letI := P.finite_labels
  obtain ⟨b,hb⟩ := (diag_zero_iff P h ℚ ξ p hk).mp hd
  funext e
  apply (readout_injective_iff D R h).mpr hc
  funext a
  rw [diff_apply,map_sub,Pi.sub_apply,correction_apply,correction_apply]
  exact treeSum_sub_readout P h hk _ b hb hvis a e

end SHIGURE.Diagnostic.Operation
