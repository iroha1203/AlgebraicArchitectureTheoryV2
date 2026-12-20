import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Constant
import Formal.SHIGURE.Part5.Diagnostics.DefectSix

/-!
# 定理20.14　定数 Law の診断欠損

## Implementation notes

定理16.3 の `defect` を生成済みの Law 値比較に適用する。始域の消滅から
余核を可視グラフの H¹ と同定し、閉路側は周期、道側は原始元の存在で計算する。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic Diagnostic.Defect
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ] (closed : Bool)

/-- 定理20.14 の定数 Law によって生成された比較の一次誘導射。 -/
abbrev constantMap :=
  (system k closed).lawOne Λ (constant k) (constant_sufficient k)

/-- 定数 Law の比較は粗い側が一点なので零写像。 -/
theorem constantMap_zero : constantMap k Λ closed = 0 := by
  apply LinearMap.ext
  intro x
  have hx : x = 0 := (coarse_law_zero Λ (constant k) (constant_sufficient k) closed).elim x _
  rw [hx, map_zero, map_zero]

/-- 定理20.14 の定数 Law の比較の余核は全支持での細かい側の H¹ と同型。 -/
def constantCoker :
    Coker (constantMap k Λ closed) ≃ₗ[Λ]
      ((fine closed (Set.univ : Set (C k))).cochains Λ).homology 1 :=
  (Submodule.quotEquivOfEqBot _ (by rw [constantMap_zero, LinearMap.range_zero])).trans
    (constantEquiv k Λ closed)

/-- 定理20.14 の粗い側は一次が零であり、定数 Law の比較の核も零次元。 -/
theorem constant_kernel : Module.finrank Λ (constantMap k Λ closed).ker = 0 := by
  haveI := coarse_law_zero Λ (constant k) (constant_sufficient k) closed
  exact Module.finrank_zero_of_subsingleton

/-- 定理20.14 の道側の診断欠損は (0,0)。 -/
theorem path_defect : defect (constantMap k Λ false) = (0, 0) := by
  haveI := path_zero Λ (Set.univ : Set (C k))
  exact Prod.ext (constant_kernel k Λ false)
    ((constantCoker k Λ false).finrank_eq.trans Module.finrank_zero_of_subsingleton)

/-- 定理20.14 の閉路側の診断欠損は (0,1)。 -/
theorem cycle_defect : defect (constantMap k Λ true) = (0, 1) :=
  Prod.ext (constant_kernel k Λ true)
    (((constantCoker k Λ true).trans (periodEquiv k Λ)).finrank_eq.trans (Module.finrank_self Λ))

end
end SHIGURE.LawSupport.Cycle
