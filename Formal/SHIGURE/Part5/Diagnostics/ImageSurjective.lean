import Formal.SHIGURE.Part5.Diagnostics.ImageFactor

/-!
# 構成16.5　順像係数の各成分を評価する細セル

## Implementation notes

頂点と辺では連結成分の代表を取り、面では離散集合の元が持つ細面を使う。
辺と面で ε の単射性に必要なのは各成分に写る細セルの存在である。
退化する細セルがない場合も含めるため、像を `some` に限って全射性を述べる。
-/

universe u
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5(3) の ε の次数 0 の単射性を支える `factor` の補題。
命題16.2 の粗細セル対応と整合条件のもとで、各 Φ の成分を代表する細頂点を取る。 -/
theorem factor_v_surjective : Function.Surjective (factor m hm).v := by
  rintro ⟨c, x⟩
  obtain ⟨v, rfl⟩ := part_surjective (phi m hm c) x
  exact ⟨v.val, mark_eq m hm v.val v.property⟩

/-- 構成16.5(3) の ε の次数 1 の単射性を支える `factor` の補題。
命題16.2 の粗細セル対応と整合条件のもとで、各 Γ の成分を代表する細辺を取る。 -/
theorem factor_e_surjective (e : (middle m hm).E) :
    ∃ a, (factor m hm).e a = some e := by
  obtain ⟨d, x⟩ := e
  obtain ⟨a, rfl⟩ := part_surjective (gamma m hm d) x
  exact ⟨a.val, sendEdge_some m hm a.val d a.property⟩

/-- 構成16.5(3) の ε の次数 2 の単射性を支える `factor` の補題。
命題16.2 の粗細セル対応と整合条件のもとで、各 Ψ の元から細面を取り出す。 -/
theorem factor_f_surjective (b : (middle m hm).F) :
    ∃ f, (factor m hm).f f = some b := by
  obtain ⟨d, f⟩ := b
  exact ⟨f.val, sendFace_some m f.val d f.property⟩

end SHIGURE.Diagnostic.Image
