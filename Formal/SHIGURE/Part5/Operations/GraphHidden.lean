import Formal.SHIGURE.Part5.Operations.GraphSingle
import Formal.SHIGURE.Part5.Operations.ReadCorrection

/-!
# 定理16.13　不可視の非橋辺での零性反映の失敗

## Implementation notes

構成16.12 の商群で原始操作を一回だけ指定し、局所状態を全頂点で零とする。
関係完全性を要する係数同型を使わず、ラベルを保存する読取射の一座標で
閉路和を計算する。指定辺を正向きに通る閉路を取るので、本文の符号は正になる。
-/

universe u v w z
namespace SHIGURE.Diagnostic.Operation

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R)

/-- 定理16.13 の非橋辺可視性の必要性。構成16.12 の支持、ラベル保存関係、
面なし有限単純グラフの下で、ラベル `a` で見えない非橋辺 `e` があれば、
そのラベルの原始操作から診断だけが消える実際の遷移を構成できる。 -/
theorem exists_diag_zero_obstruction_ne_zero_of_hidden (hk : Simple K)
    (e : K.E) (he : ¬ (graph K).IsBridge (ends K e))
    (a : Label D.value) (ha : ¬ ∃ f : (P.visible a).E, f.val = e) :
    ∃ (p : L × S) (ξ : K.E → Moves R),
      label D p = a ∧ ξ e = step R p ∧ (∀ f, f ≠ e → ξ f = 0) ∧
      readout D R h (mismatch K R ξ 0 e) a = 1 ∧
      (∃ c : (graph K).Walk (K.s e) (K.s e), c.IsCycle ∧ ends K e ∈ c.edges ∧
        walkSum (weight K (fun f => readout D R h (mismatch K R ξ 0 f) a)) c = 1) ∧
      diag P h ℚ hk ξ 0 = 0 ∧ obstruction K R ξ 0 ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := exists_unit D R h a
  have hone : readout D R h (step R p) a = 1 := (hp a).trans (if_pos rfl)
  have hlabel : label D p = a := by
    by_contra hne
    rw [readout_step, if_neg (Ne.symm hne)] at hone
    exact zero_ne_one hone
  let ξ : K.E → Moves R := Pi.single e (step R p)
  have hξ : ξ e = step R p := Pi.single_eq_same _ _
  have hoff : ∀ f, f ≠ e → ξ f = 0 := fun _ hf => Pi.single_eq_of_ne hf _
  have hm : mismatch K R ξ 0 = ξ := by
    funext f
    simp only [mismatch_coord, Pi.zero_apply, add_zero, sub_zero]
  let g := fun f => readout D R h (mismatch K R ξ 0 f) a
  have hg : g e = 1 := by
    dsimp only [g]
    rw [hm, hξ, hone]
  have hg₀ (f : K.E) (hf : f ≠ e) : g f = 0 := by
    dsimp only [g]
    rw [hm, hoff f hf, map_zero, Pi.zero_apply]
  refine ⟨p, ξ, hlabel, hξ, hoff, hg, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hs⟩ := exists_isCycle_walkSum_eq_of_single K hk e g he hg₀
    refine ⟨c, hc, ?_, hs.trans hg⟩
    by_contra hmiss
    exact one_ne_zero ((hs.trans hg).symm.trans
      (walkSum_eq_zero_of_single_notMem K hk e g hg₀ c hmiss))
  · refine (diag_zero_iff P h ℚ ξ 0 hk).mpr ⟨0, ?_⟩
    intro b f
    rw [hm, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, sub_self]
    by_cases hf : f.val = e
    · have hba : b ≠ a := by
        rintro rfl
        exact ha ⟨f, hf⟩
      rw [hf, hξ, hp, if_neg hba, Int.cast_zero]
    · rw [hoff _ hf, map_zero, Pi.zero_apply, Int.cast_zero]
  · intro hz
    obtain ⟨n, hn⟩ := (edgeClass_zero_iff K R _).mp hz
    apply not_exists_sub_eq_of_single K hk e g he hg₀ (by rw [hg]; exact one_ne_zero)
    refine ⟨fun v => readout D R h (n v) a, fun f => ?_⟩
    dsimp only [g]
    rw [← hn, diff_apply, map_sub, Pi.sub_apply]

end SHIGURE.Diagnostic.Operation
