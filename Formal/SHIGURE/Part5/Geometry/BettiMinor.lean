import Formal.SHIGURE.Part5.Geometry.BettiBlock

/-!
# 補題D.4　小行列式による階数判定

## Implementation notes

階数の下限を非零小行列式の存在で表し、剰余体での非消滅から基本開集合を得る。
行を選んだ後にその部分行列の列を選ぶことで、二つの独立な族が同じ正方部分行列を
定めるようにする。逆向きには転置して行の制限による階数の不等式を二度使う。
-/

namespace SHIGURE.Diagnostic.Betti

variable {K : Type*} [Field K] {I J : Type*} [Fintype I] [Fintype J]

/-- 補題D.4 の `minor` の行・列選択に使う補題。有限自由加群の特殊化で得る
有限族から、その張る空間の次元以下の任意の本数の独立な部分族を取る。 -/
private theorem independent_selection {V : Type*} [AddCommGroup V] [Module K V]
    (v : I → V) {t : ℕ} (h : t ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ a : Fin t → I, LinearIndependent K (v ∘ a) := by
  obtain ⟨ι, b, hb, hspan, hli⟩ := exists_linearIndependent' K v
  letI := Fintype.ofInjective b hb
  rw [← hspan, finrank_span_eq_card hli] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin t).le.trans h)
  exact ⟨b ∘ e, hli.comp e e.injective⟩

/-- 補題D.4 の `minor` と `Matrix.rank` を結ぶ判定。体と有限な行・列の添字は
剰余体上の有限階数自由加群に由来し、ブロック対角行列に次数 `n₁ - r + 1` で適用する。 -/
theorem le_rank_iff (A : Matrix J I K) (t : ℕ) :
    t ≤ A.rank ↔ ∃ (r : Fin t → J) (c : Fin t → I), minor A r c ≠ 0 := by
  constructor
  · intro h
    rw [A.rank_eq_finrank_span_row] at h
    obtain ⟨r, hr⟩ := independent_selection A.row h
    let M := A.submatrix r id
    have hrow : LinearIndependent K M.row := hr
    have ht : t ≤ M.rank := by rw [hrow.rank_matrix, Fintype.card_fin]
    rw [M.rank_eq_finrank_span_cols] at ht
    obtain ⟨c, hc⟩ := independent_selection M.col ht
    have hcol : LinearIndependent K (A.submatrix r c).col := hc
    exact ⟨r, c, ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcol)).ne_zero⟩
  · rintro ⟨r, c, h⟩
    have hrow : LinearIndependent K (A.submatrix r c).row :=
      Matrix.linearIndependent_rows_of_det_ne_zero h
    calc
      t = (A.submatrix r c).rank := by rw [hrow.rank_matrix, Fintype.card_fin]
      _ = (A.submatrix r c).transpose.rank := (Matrix.rank_transpose _).symm
      _ ≤ (A.submatrix r id).transpose.rank :=
        Matrix.rank_submatrix_le c (Equiv.refl _) (A.submatrix r id).transpose
      _ = (A.submatrix r id).rank := Matrix.rank_transpose _
      _ ≤ A.rank := Matrix.rank_submatrix_le r (Equiv.refl _) A

end SHIGURE.Diagnostic.Betti
