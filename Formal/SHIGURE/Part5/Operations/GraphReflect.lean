import Formal.SHIGURE.Part5.Operations.GraphCorrection
import Formal.SHIGURE.Part5.Operations.GraphHidden
import Formal.SHIGURE.Part5.Operations.GraphBridge

/-!
# 定理16.13　零性反映の必要十分条件

## Implementation notes

与えられた不一致の診断から得る補正と、その補正の全ての頂点での実行を明記する。逆向きと必要性は作用の読み取りと不可視辺の例から得る。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R) (hc : Complete D R)

variable (hk : Simple K)
  (hvis : ∀ f : K.E, ¬ (graph K).IsBridge (ends K f) →
      ∀ a : Label D.value, ∃ i : (P.visible a).E, i.val = f)
  (ξ : K.E → Moves R) (p : K.V → Moves R)

include hc hvis in
/-- 定理16.13 の三条件同値。構成16.12 の指定類について、診断消滅、実際の障害の消滅、
整数補正の存在を結ぶ。関係完全性と非橋辺可視性は診断から実際の障害に戻るときに使う。 -/
theorem reflection :
    (diag P h ℚ hk ξ p = 0 ↔ obstruction K R ξ p = 0) ∧
    (obstruction K R ξ p = 0 ↔ ∃ n, diff K R n = mismatch K R ξ p) := by
  refine ⟨⟨fun hd => ?_,fun ho => ?_⟩, edgeClass_zero_iff _ _ _⟩
  · exact (edgeClass_zero_iff K R _).mpr ⟨_, diff_correction P h hc hk hvis ξ p hd⟩
  · rw [diag_eq,ho,map_zero]

include hvis in
/-- 定理16.13 の実際の原始整数操作。全域木から構成した補正をどの頂点でも
有限回の作用に分解し、更新後に全ての遷移を満たすことを確認する。 -/
theorem execute_correction (hd : diag P h ℚ hk ξ p = 0) :
    let n := correction P h hc (mismatch K R ξ p)
    let q := fun v => (restore R n v).support.toList.foldl
      (fun y i => y + restore R n v i • step R i) (p v)
    q = p + n ∧ ∀ e, transition K R ξ (K.s e) (K.t e) (q (K.s e)) = q (K.t e) := by
  intro n q
  have eq : q = p + n := foldl_restore R n p
  rw [eq]
  exact ⟨rfl,(diff_eq_mismatch_iff K R ξ p hk _).mp (diff_correction P h hc hk hvis ξ p hd)⟩

include hc in
/-- 定理16.13 の一様な零性反映の判定。任意の状態と遷移で反映するならば、
どのラベルでも全ての非橋辺が見える。逆向きには関係完全性を使う。 -/
theorem reflection_iff :
    (∀ ξ p, diag P h ℚ hk ξ p = 0 → obstruction K R ξ p = 0) ↔
    ∀ f : K.E, ¬ (graph K).IsBridge (ends K f) →
      ∀ a : Label D.value, ∃ i : (P.visible a).E, i.val = f := by
  constructor
  · intro hr e he a
    by_contra ha
    obtain ⟨_,ξ,_,_,_,_,_,hd,ho⟩ := exists_diag_zero_obstruction_ne_zero_of_hidden P h hk e he a ha
    exact ho (hr ξ 0 hd)
  · intro hv ξ p
    exact (reflection P h hc hk hv ξ p).1.mp

end SHIGURE.Diagnostic.Operation
