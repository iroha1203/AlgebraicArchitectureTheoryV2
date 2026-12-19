import Formal.SHIGURE.Part5.Operations.CoverSpecified
import Formal.SHIGURE.Part5.Operations.CoverMatching
import Formal.SHIGURE.Part5.Operations.GraphReflect

/-!
# 構成16.12　実際の整数操作による大域状態

## Implementation notes

頂点の順序を仮定に残さないように有限性から列挙を選ぶ。全域木で得た補正による大域切断も明示して、各頂点への制限が実行した原始操作の結果に等しいことを確認する。
-/

open CategoryTheory
universe z u v w
noncomputable section
namespace SHIGURE.Diagnostic.Operation
open Cech


/-- 構成16.12 の実際の指定障害を、定理12.5 を通じて大域状態の存在と同定する。
頂点の順序は §16.5 の有限性から得る。 -/
theorem obstruction_zero_iff_global {S L : Type u} (K : Cells.{z}) (R : L × S → L × S → Prop)
    (ξ : K.E → Moves R) (h : Simple K) (p : K.V → Moves R) :
    obstruction K R ξ p = 0 ↔ Nonempty (States K ξ ⊤) := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin K.V
  letI := LinearOrder.lift' e e.injective
  rw [← specified_zero_iff_global K ξ h, ← signEquiv_obstruction K R ξ h p,
    EmbeddingLike.map_eq_zero_iff]

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R) (hc : Complete D R)

/-- 定理16.13 の全域木による整数生成操作の後の状態を構成16.12 の層で貼り合わせる。
非橋辺の可視性と関係完全性から全辺の遷移条件を得て、頂点値まで一致する大域切断を得る。 -/
theorem execute_global (hk : Simple K)
    (hvis : ∀ f : K.E, ¬ (graph K).IsBridge (ends K f) →
      ∀ a : Label D.value, ∃ i : (P.visible a).E, i.val = f)
    (ξ : K.E → Moves R) (p : K.V → Moves R) (hd : diag P h ℚ hk ξ p = 0) :
    let n := correction P h hc (mismatch K R ξ p)
    let q := fun v => (restore R n v).support.toList.foldl
      (fun y i => y + restore R n v i • step R i) (p v)
    ∃! x : States K ξ ⊤, ∀ v : K.V, stateAt K ξ x ⟨Sum.inl v,trivial⟩ = q v := by
  intro n q
  have he : ∀ e, q (K.s e) + ξ e = q (K.t e) := by
    intro e
    have eq := (execute_correction P h hc hk hvis ξ p hd).2 e
    rw [transition_forward K R ξ hk] at eq
    exact eq
  refine ⟨(globalEquiv K ξ).symm ⟨q,he⟩, fun v => globalEquiv_symm_apply K ξ _ v, ?_⟩
  intro y hy
  apply (globalEquiv K ξ).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (funext fun v => (globalEquiv_apply K ξ y v).trans (hy v))

end SHIGURE.Diagnostic.Operation
