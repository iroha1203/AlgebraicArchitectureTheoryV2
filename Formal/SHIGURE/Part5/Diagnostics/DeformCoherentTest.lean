import Formal.SHIGURE.Part5.Diagnostics.DeformCoherent
import Formal.SHIGURE.Part5.Diagnostics.DeformBothTest

/-!
# 定理16.22　両端の比較の検査

## Implementation notes

一頂点のループで、両端を同じ写像で比較する場合と片方だけで鎖を消す場合を区別する。
-/

universe u v w r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M K' L' M' : Cells.{u}} {Λ : Type r} [CommRing Λ]

open Example Finsupp

/-- 定理16.22 の空列の両端を恒等射で比較する。 -/
theorem loop_coherent :
    (Strong.ident loop ℤ).both.Coherent (Strong.ident loop ℤ).both
      (Chain.ident loop ℤ) (Chain.ident loop ℤ) :=
  Both.Coherent.ident _

/-- 定理16.22 の可換性の反例で使う零鎖写像。 -/
def loop_zero : Chain loop loop ℤ where
  v := 0
  e := 0
  f := 0
  comm₁ _ := map_zero _
  comm₂ _ := map_zero _

/-- 定理16.22 の空列の片端でのみ鎖を消すと可換性が破れる。 -/
theorem loop_incoherent :
    ¬ (Strong.ident loop ℤ).both.Coherent (Strong.ident loop ℤ).both
      loop_zero (Chain.ident loop ℤ) := by
  intro h
  have e := congrArg (fun a : Chain loop loop ℤ => a.v (single () 1)) h.maps.1
  change single () (1 : ℤ) = 0 at e
  exact one_ne_zero (single_eq_zero.mp e)

end SHIGURE.Diagnostic.Deformation
