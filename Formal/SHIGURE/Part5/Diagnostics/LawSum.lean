import Formal.SHIGURE.Part5.Diagnostics.LawFamily
import Formal.SHIGURE.Part5.Diagnostics.FamilySum

/-!
# 定義16.1　可視部分系の直和と診断微分

## Implementation notes

全射の定義域と評価の添字の有限性から直和表示を適用する。実現値以外の有限性は使わない。
-/

open CategoryTheory
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic
variable {S L : Type u} {W : L → Type v} {T : Type w} {K : Cells.{z}}
open scoped DirectSum
namespace Input
variable {D : ReadingData S L W} (P : Input D K T) (Λ : Type r) [CommRing Λ]

/-- 定義16.1 の Law 値複体の各次数は有限生成。 -/
theorem finite_X (n : ℤ) : Module.Finite Λ ((P.complex Λ).X n) := by
  letI := P.finite_labels
  exact Family.finite_complex_X P.visible Λ n

/-- 定義16.1 の第一微分は各ラベルの端点差の直和。 -/
theorem sum_zero (x : ⨁ a, ((P.visible a).V → Λ)) :
    letI := P.finite_labels
    (P.complex Λ).d 0 1 (Family.sumEquiv0 P.visible Λ x) =
      Family.sumEquiv1 P.visible Λ (DirectSum.lmap (fun a => (P.visible a).d0 Λ) x) := by
  letI := P.finite_labels
  exact DFunLike.congr_fun (Family.d0_comp_sumEquiv0 P.visible Λ) x

/-- 定義16.1 の第二微分は各ラベルの交代和の直和。 -/
theorem sum_one (x : ⨁ a, ((P.visible a).E → Λ)) :
    letI := P.finite_labels
    (P.complex Λ).d 1 2 (Family.sumEquiv1 P.visible Λ x) =
      Family.sumEquiv2 P.visible Λ (DirectSum.lmap (fun a => (P.visible a).d1 Λ) x) := by
  letI := P.finite_labels
  exact DFunLike.congr_fun (Family.d1_comp_sumEquiv1 P.visible Λ) x

end Input
end SHIGURE.Diagnostic
