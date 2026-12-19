import Formal.SHIGURE.Part5.Operations.Cover
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverVertex

/-!
# 構成16.12 の被覆の順序付き交差

## Implementation notes

定理12.5 の Čech 複体で用いる `Simplex` に沿って `star` の交差を計算する。
頂点の全順序は有限な添字集合の列挙に使う。辺の向きは遷移の符号に関わるため、
添字の順序に合わせて固定せず、両向きを区別して取り出す。
-/

open SHIGURE.Cech
universe z
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) [LinearOrder K.V]

/-- §16.5 の二重交差を定理12.5 の `overlap` から取り出す API 補題。
順序付き 1 単体の添字はちょうど二つである。 -/
theorem overlap_pair (s : Simplex K.V 1) :
    (overlap (star K) s).val = star K (s 0) ∩ star K (s 1) := by
  ext a
  exact (mem_overlap (star K) s a).trans (Fin.forall_fin_two (p := fun i => a ∈ star K (s i)))

/-- 構成16.12 の辺座標と定理12.5 の順序付き 1 単体を比較するための `pair` の
API 補題。二頂点の順序は単体の狭義単調性から得る。 -/
theorem pair_ext (s : Simplex K.V 1) :
    pair (s.strictMono (show (0 : Fin 2) < 1 by decide)) = s := by
  ext i
  revert i
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

/-- 構成16.12 の有向遷移を読むための `star` の API 補題。§16.5 の非空二重交差
から辺を取り出す。二頂点の相異は順序付き 1 単体から従う。 -/
theorem pair_has_edge (s : Simplex K.V 1) (h : (overlap (star K) s).val.Nonempty) :
    ∃ e, (K.s e = s 0 ∧ K.t e = s 1) ∨ (K.s e = s 1 ∧ K.t e = s 0) := by
  rw [overlap_pair] at h
  obtain ⟨a, h₀, h₁⟩ := h
  obtain ⟨e, _, he⟩ := star_common K (s.strictMono (show (0 : Fin 2) < 1 by decide)).ne h₀ h₁
  exact ⟨e, Sym2.eq_iff.mp he⟩

/-- 構成16.12 で三重整合式が不要となる理由を示す `overlap` の API 補題。
§16.5 の三重交差の空性は、異なる三頂点を選べる単体と `star` の構成から従う。 -/
theorem overlap_high {n : ℕ} (s : Simplex K.V (n + 2)) :
    (overlap (star K) s).val = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro a ha
  let i : Fin (n + 2 + 1) := ⟨0, by omega⟩
  let j : Fin (n + 2 + 1) := ⟨1, by omega⟩
  let k : Fin (n + 2 + 1) := ⟨2, by omega⟩
  have h := (mem_overlap (star K) s a).mp ha
  obtain ⟨e, he, hij⟩ := star_common K (s.injective.ne (show i ≠ j by simp [i, j])) (h i) (h j)
  obtain ⟨f, hf, hik⟩ := star_common K (s.injective.ne (show i ≠ k by simp [i, k])) (h i) (h k)
  have hef : e = f := Sum.inr.inj (he.symm.trans hf)
  rw [hef] at hij
  exact s.injective.ne (show j ≠ k by simp [j, k]) (Sym2.congr_right.mp (hij.symm.trans hik))

end SHIGURE.Diagnostic.Operation
