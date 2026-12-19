import Formal.SHIGURE.Part5.Diagnostics.TransExact
import Formal.SHIGURE.Part5.Diagnostics.DefectExact

/-!
# 定理16.6　比較の一次の核

## Implementation notes

構成16.5 の原始比較をそのまま一次コホモロジーに移す。定理16.3 の相殺の始域は評価の単射性により消える。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の η の一次コホモロジーにおける作用。 -/
abbrev a := (HomologicalComplex.homologyMap (eta m hm) 1).hom

/-- 定理16.6 の原始比較の一次コホモロジーにおける作用。 -/
abbrev T := (HomologicalComplex.homologyMap (original m hm) 1).hom

/-- 定理16.6 の一次比較は a と b の合成。 -/
theorem T_eq : T m hm = (b m hm).comp (a m hm) := by
  rw [T, decompose, HomologicalComplex.homologyMap_comp]
  rfl

/-- 定理16.6 の一次比較の核は定数による持ち上げの核と一致する。 -/
theorem ker_T : LinearMap.ker (T m hm) = LinearMap.ker (a m hm) := by
  rw [T_eq, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr (b_injective m hm))]

end SHIGURE.Diagnostic.Image
