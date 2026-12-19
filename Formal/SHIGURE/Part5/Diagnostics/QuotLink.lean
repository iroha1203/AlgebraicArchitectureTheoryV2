import Formal.SHIGURE.Part5.Diagnostics.QuotMap

/-!
# 定理16.6　一次での順像係数の像

## Implementation notes

構成16.5 のグラフ Γ の辺は混在面に対応する。混在面ごとの等式を `onComponent` に
渡せば、各成分の代表を選ばずに細辺の値を順像係数へ降ろせる。
-/

universe u
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の短完全列の一次で使う `eps` の像の判定。
命題16.2 の原始セル対応 `m` と整合性 `hm` のもとで、§16.3 の有理コチェイン
`z` が退化辺で消え、混在面の二つの写る辺で一致することが必要十分である。 -/
theorem one_image (z : K.E → ℚ) :
    ((∀ a : VerticalEdge m, z a.val = 0) ∧
      (∀ e (f : OverMixed m e), z (other m hm f).val = z (K.e02 f.val))) ↔
    ∃ y : Links m hm → ℚ, (eps m hm).f 1 y = z := by
  constructor
  · rintro ⟨hv, hmix⟩
    let y : Links m hm → ℚ := fun x =>
      onComponent (gamma m hm x.1) (fun a => z a.val) (fun f => (hmix x.1 f).symm) x.2
    refine ⟨y, ?_⟩
    funext a
    rw [eps_one]
    cases h : m.e a with
    | none =>
      rw [sendEdge_none m hm a h]
      exact (hv ⟨a, h⟩).symm
    | some e =>
      rw [sendEdge_some m hm a e h]
      exact onComponent_part (gamma m hm e) (fun b => z b.val)
        (fun f => (hmix e f).symm) ⟨a, h⟩
  · rintro ⟨y, rfl⟩
    constructor
    · intro a
      rw [eps_one, sendEdge_none m hm _ a.property]
      rfl
    · intro e f
      rw [eps_one, eps_one, sendEdge_mixed m hm f]

end SHIGURE.Diagnostic.Image
