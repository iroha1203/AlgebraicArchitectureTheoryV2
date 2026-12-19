import Formal.SHIGURE.Part5.Diagnostics.TransCoker
import Formal.SHIGURE.Part5.Diagnostics.DefectNatural

/-!
# 定理16.6　余核短完全列の自然性

## Implementation notes

構成16.5 の二つの比較について、係数の持ち上げと五項列の連結射までを保つ
線形写像を考える。一般の細分からこれらの写像が自動的に得られるとは仮定しない。
余核と核の縦の射は定理16.3 の `Defect.mapCoker` と `Defect.mapKer` で誘導する。
直和への分解を選ぶと選択との整合性が必要になるため、両正方形は代表元で計算する。
-/

universe u v
namespace SHIGURE.Diagnostic.Image

variable {K M : Cells.{u}} {K' M' : Cells.{v}}
  {m : CellMap K M} {hm : m.Compatible} {n : CellMap K' M'} {hn : n.Compatible}
  {coarse : (M.cochains ℚ).homology 1 →ₗ[ℚ] (M'.cochains ℚ).homology 1}
  {coeff : (direct m hm).homology 1 →ₗ[ℚ] (direct n hn).homology 1}
  {fine : (K.cochains ℚ).homology 1 →ₗ[ℚ] (K'.cochains ℚ).homology 1}
  (ha : coeff.comp (a m hm) = (a n hn).comp coarse)
  (hb : fine.comp (b m hm) = (b n hn).comp coeff)

include ha hb in
/-- 定理16.6 の余核写像に使う可換式。構成16.5 の分解の両段に関する
可換式から、原始比較の一次コホモロジーにおける可換性を導く。 -/
theorem T_square : fine.comp (T m hm) = (T n hn).comp coarse := by
  rw [T_eq, T_eq]
  exact Defect.comp_square ha hb

/-- 定理16.6 の余核短完全列の自然性。命題16.2 の適合条件を満たす二つの
比較の間で、構成16.5 の `a` と五項列の `b`、`toR`、`τ` に関する可換式を
満たす射に対し、短完全列の二つの正方形がともに可換になる。 -/
theorem cokerSequence_natural
    {fiber : R m hm →ₗ[ℚ] R n hn}
    {second : (direct m hm).homology 2 →ₗ[ℚ] (direct n hn).homology 2}
    (hr : fiber.comp (toR m hm) = (toR n hn).comp fine)
    (hτ : second.comp (τ m hm) = (τ n hn).comp fiber) :
    (Defect.mapCoker (T_square ha hb)).comp (cokerPush m hm) =
      (cokerPush n hn).comp (Defect.mapCoker ha) ∧
    (Defect.mapKer hτ).comp (cokerProject m hm) =
      (cokerProject n hn).comp (Defect.mapCoker (T_square ha hb)) := by
  constructor
  · apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (a m hm).range.mkQ_surjective y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cokerPush_apply,
      Defect.mapCoker_apply, Defect.mapCoker_apply, cokerPush_apply]
    exact congrArg (T n hn).range.mkQ (LinearMap.congr_fun hb x)
  · apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (T m hm).range.mkQ_surjective y
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Defect.mapKer_val,
      cokerProject_apply, Defect.mapCoker_apply, cokerProject_apply]
    exact LinearMap.congr_fun hr x

end SHIGURE.Diagnostic.Image
