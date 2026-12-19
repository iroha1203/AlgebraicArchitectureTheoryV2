import Formal.SHIGURE.Part5.Operations.ReadInduced

/-!
# 構成16.12　頂点補正の診断と原始操作への接続

## Implementation notes

任意の係数での補正の微分を示す。特に有理診断で指定された零性は可視ポテンシャルの存在と同値になる。
-/

open CategoryTheory
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R)
  (Λ : Type r) [CommRing Λ]

variable (ξ : K.E → Moves R) (p : K.V → Moves R)

/-- 構成16.12 の局所状態を更新したときの診断コサイクルの変化。 -/
theorem read_mismatch_add (n : K.V → Moves R) :
    readEdge P h Λ (mismatch K R ξ (p+n)) =
      readEdge P h Λ (mismatch K R ξ p) -
        (show Family.C1 P.visible Λ from (P.complex Λ).d 0 1 (readVertex P h Λ n)) := by
  rw [mismatch_add,map_sub,read_diff]

/-- 構成16.12 の局所状態を直す補正は原始整数操作で実現でき、診断の微分原像になる。 -/
theorem repair_read (n : K.V → Moves R) (hn : diff K R n = mismatch K R ξ p) :
    (∀ v, act R (p v) (restore R n v) = (p+n) v) ∧
    mismatch K R ξ (p+n) = 0 ∧
    (P.complex Λ).d 0 1 (readVertex P h Λ n) = readEdge P h Λ (mismatch K R ξ p) := by
  exact ⟨fun v => act_restore R n v _, by rw [mismatch_add,hn,sub_self], by rw [← read_diff,hn]⟩

/-- 定理16.13 に渡す診断消滅の条件。構成16.12 の診断類に定義16.1 の微分の座標式を使う。 -/
theorem diag_zero_iff (hk : Simple K) :
    diag P h Λ hk ξ p = 0 ↔ ∃ b : Family.C0 P.visible Λ, ∀ a (e : (P.visible a).E),
      (readout D R h (mismatch K R ξ p e.val) a : Λ) =
        b a ((P.visible a).t e) - b a ((P.visible a).s e) := by
  rw [diag_eq_visibleClass,visibleClass_zero]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b, fun a e => ?_⟩
    exact (congrFun (congrFun hb a) e).symm.trans (P.d_zero Λ b a e)
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    funext a e
    exact (P.d_zero Λ b a e).trans (hb a e).symm

end SHIGURE.Diagnostic.Operation
