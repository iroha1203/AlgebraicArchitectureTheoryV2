import Formal.SHIGURE.Part5.Diagnostics.ConfluenceEval
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceSign

/-!
# 命題16.10　交代微分の合成と下位セルからの制限

## Implementation notes

下位セルから上位セルに移ると見えるブロックが減る。同じ交差の添字を読み出す制限で比較し、交代和の各項と可換することを示す。セルによって縮約に使う最大元は変わり得るので、縮約の自然性は使わない。
-/

open Finset
open scoped Classical
noncomputable section
namespace SHIGURE.Diagnostic.Confluence
variable {ι Λ T : Type*} [CommRing Λ]

variable {C D E : Finset ι} (n : ℕ)

/-- 命題16.10 の一セルにおける制限。可視性の包含 h を満たす下位セルから座標を読む。 -/
def restrict (h : C ⊆ D) (Λ : Type*) [CommRing Λ] : Row D n Λ →ₗ[Λ] Row C n Λ where
  toFun z S := z ⟨S.val, S.property.1.trans h, S.property.2.1, S.property.2.2.mono h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 命題16.10 で二段の包含に沿って同じ添字を制限する。 -/
theorem restrict_comp (h : C ⊆ D) (g : D ⊆ E) (z : Row E n Λ) :
    restrict n h Λ (restrict n g Λ z) = restrict n (h.trans g) Λ z := rfl

variable [LinearOrder ι]

/-- 命題16.10 の交代和の合成は零。各項の添字は元の交差の添字集合に含まれる。 -/
theorem delta_delta (z : Row C n Λ) :
    delta C (n+1) Λ (delta C n Λ z) = 0 := by
  funext S
  refine Eq.trans ?_ (alt_alt (eval z) S.val)
  apply sum_congr rfl
  intro i _
  rw [eval_delta _ _ ((erase_subset i S.val).trans S.property.1)]

/-- 命題16.10 の一セルの交代微分は、定義16.1 の下位セルからの制限と可換する。 -/
theorem delta_restrict (h : C ⊆ D) (z : Row D n Λ) :
    delta C n Λ (restrict n h Λ z) = restrict (n+1) h Λ (delta D n Λ z) := by
  funext S
  change alt _ S.val = alt _ S.val
  apply sum_congr rfl
  intro i hi
  have he : S.val.erase i ⊆ C := (erase_subset i S.val).trans S.property.1
  have hc : (S.val.erase i).card = n := by
    rw [card_erase_of_mem hi, S.property.2.1, Nat.add_sub_cancel]
  apply congrArg (_ * ·)
  exact (eval_index (restrict n h Λ z) ⟨_,he,hc,S.property.2.2⟩).trans
    (eval_index z ⟨_,he.trans h,hc,S.property.2.2.mono h⟩).symm

end SHIGURE.Diagnostic.Confluence
