import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Product
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Lifts

/-!
# 例20.15　交差の持ち上げと微分の貼り合わせ

## Implementation notes

実セル交差への差制限と和集合からの制限の公式を同じ短完全列で使う。
第一領域でのみ非零となる持ち上げを直和に戻し、差制限の値と微分の
両方を検証する。全域での原始元の存在は仮定しない。
-/

namespace SHIGURE.LawSupport.Cycle

open CategoryTheory Diagnostic Diagnostic.Gluing
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の二つの領域による式 (16.24a) の短複体。 -/
abbrev localRow := (fineArea k).row Λ (leftFiber k) (rightFiber k)

/-- 例20.15 の一組の頂点関数を短完全列の中項に取る。 -/
def lifted : (localRow k Λ).X₂.X 0 :=
  (prodEquiv ((leftArea k).complex Λ) ((rightArea k).complex Λ) 0).symm (sideX k Λ, 0)

/-- 例20.15 の実セル交差への差制限が (0,1) の代表になる。 -/
theorem lift_restrict :
    (localRow k Λ).g.f 0 (lifted k Λ) = (singleClosed (fineMeet k) Λ (zeta k Λ)).val := by
  unfold localRow lifted
  erw [Area.row_g_zero, LinearEquiv.apply_symm_apply]
  funext l p
  exact sub_zero (spike k Λ p.val)

/-- 例20.15 の持ち上げの微分は a₀ の一点支持の辺関数に貼り合わさる。 -/
theorem lift_glue :
    (localRow k Λ).f.f 1 (unionCycle k Λ).val = (localRow k Λ).X₂.d 0 1 (lifted k Λ) := by
  apply (prodEquiv ((leftArea k).complex Λ) ((rightArea k).complex Λ) 1).injective
  have hd := ConcreteCategory.congr_hom (Family.complex_d_zero (leftArea k).cells Λ)
    (sideX k Λ)
  have h := prod_d_first ((leftArea k).complex Λ) ((rightArea k).complex Λ) (sideX k Λ)
  exact (((fineArea k).row_f_one Λ (leftFiber k) (rightFiber k) (unionPulse k Λ)).trans
    (pulse_diagonal k Λ)).trans (h.trans (Prod.ext hd rfl)).symm

end
end SHIGURE.LawSupport.Cycle
