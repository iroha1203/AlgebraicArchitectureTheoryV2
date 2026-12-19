import Formal.SHIGURE.Part5.Diagnostics.BlockChain
import Formal.SHIGURE.Part5.Diagnostics.BlockInclude
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# 定理16.6　退化部分の双対と各次数への制限

## Implementation notes

双対の微分を L の微分から定める。各次数の制限は出現上の関数を線形汎関数に延長してから包含に沿って引き戻す。
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

include hm in
/-- 定理16.6 の L の微分を双対化すると隣接する射の合成が零になる。 -/
theorem dual_zero :
    (l₂ m).dualMap.comp (l₁ m).dualMap = 0 := by
  rw [LinearMap.dualMap_comp_dualMap, l₁_l₂ m hm]
  refine LinearMap.ext fun z => LinearMap.ext fun x => ?_
  change z 0 = 0
  exact map_zero z

/-- 定理16.6 の Q の三項。 -/
def dualShort : ShortComplex (ModuleCat.{u} ℚ) :=
  ShortComplex.mk (ModuleCat.ofHom (l₁ m).dualMap) (ModuleCat.ofHom (l₂ m).dualMap)
    (ModuleCat.hom_ext (dual_zero m hm))

/-- 定理16.6 の退化部分の双対複体。 -/
abbrev Q := Three.complex (dualShort m hm)

/-- 定理16.6 の Q の第一微分は一次微分の双対。 -/
theorem Q_d_zero : (Q m hm).d 0 1 = ModuleCat.ofHom (l₁ m).dualMap := Three.d_zero _

/-- 定理16.6 の Q の第二微分は二次微分の双対。 -/
theorem Q_d_one : (Q m hm).d 1 2 = ModuleCat.ofHom (l₂ m).dualMap := Three.d_one _

/-- 定理16.6 の退化部分の双対への制限。 -/
def restrictDual {X Y : Type*} [AddCommGroup X] [Module ℚ X]
    (i : X →ₗ[ℚ] Chains Y) : (Y → ℚ) →ₗ[ℚ] Dual ℚ X :=
  i.dualMap.comp (llift ℚ ℚ ℚ Y).toLinearMap

/-- 定理16.6 の制限は包含された鎖で評価する。 -/
theorem restrictDual_apply {X Y : Type*} [AddCommGroup X] [Module ℚ X]
    (i : X →ₗ[ℚ] Chains Y) (z : Y → ℚ) (x : X) :
    restrictDual i z x = llift ℚ ℚ ℚ Y z (i x) := rfl

/-- 定理16.6 の制限の全射性。部分空間の汎関数を体上で延長する。 -/
theorem restrictDual_surjective {X Y : Type*} [AddCommGroup X] [Module ℚ X]
    (i : X →ₗ[ℚ] Chains Y) (hi : Function.Injective i) : Function.Surjective (restrictDual i) :=
  (LinearMap.dualMap_surjective_of_injective hi).comp (llift ℚ ℚ ℚ Y).surjective

/-- 定理16.6 の零次の制限。 -/
abbrev ρ₀ := restrictDual (i₀ m)

/-- 定理16.6 の一次の制限。 -/
abbrev ρ₁ := restrictDual (i₁ m)

/-- 定理16.6 の二次の制限。 -/
abbrev ρ₂ := restrictDual (i₂ m)

end SHIGURE.Diagnostic.Image
