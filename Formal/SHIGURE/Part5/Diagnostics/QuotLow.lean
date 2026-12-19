import Formal.SHIGURE.Part5.Diagnostics.QuotSequence
import Mathlib.Algebra.Homology.HomologySequence

/-!
# 定理16.6　零次の消滅と評価の一次単射性

## Implementation notes

一次微分の全射性の双対から Q の零次が消え、短完全列の連結射の定義域が零になる。
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の Q の零次コホモロジーは消える。 -/
theorem Q_homology_zero : IsZero ((Q m hm).homology 0) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  apply ((Q m hm).exactAt_iff' (-1) 0 1
    ((ComplexShape.up ℤ).prev_eq' (show (-1 : ℤ) + 1 = 0 by decide))
    ((ComplexShape.up ℤ).next_eq' rfl)).mpr
  apply (ShortComplex.exact_iff_mono ((Q m hm).sc' (-1) 0 1) (by
    change (Q m hm).d (-1) 0 = 0
    exact (Three.isZero_X _ (-1) (by decide) (by decide) (by decide)).eq_of_src _ _)).mpr
  change Mono ((Q m hm).d 0 1)
  rw [Q_d_zero]
  exact (ModuleCat.mono_iff_injective _).mpr
    (LinearMap.dualMap_injective_of_surjective (l₁_surjective m))

/-- 定理16.6 の b は構成16.5 の成分評価の一次コホモロジーへの作用。 -/
abbrev b := (HomologicalComplex.homologyMap (eps m hm) 1).hom

/-- 定理16.6 の b の単射性。Q の零次の消滅を長完全列に適用する。 -/
theorem b_injective : Function.Injective (b m hm) := by
  apply (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap (eps m hm) 1)).mp
  have h := (shortExact m hm).homology_exact₁ 0 1 rfl
  exact (ShortComplex.exact_iff_mono _ ((Q_homology_zero m hm).eq_of_src _ _)).mp h

end SHIGURE.Diagnostic.Image
