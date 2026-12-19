import Formal.SHIGURE.Part5.Arithmetic.Reflection
import Formal.SHIGURE.Part5.Arithmetic.BasedTest

/-!
# 定理16.29　二倍の比較による反映失敗

## Implementation notes

例16.30 の係数 −2 を持つ整数複体に対して、恒等比較とその二倍を比べる。整数核には元の側の閉元だけでなく、比較先での原始元も指定する。
-/

open Matrix CategoryTheory HomologicalComplex
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator.Reflection
open SHIGURE.Diagnostic
open SHIGURE.IntegerRegulator.Example

/-- 定理16.29 の恒等比較は全閉元で零性を反映する。 -/
theorem identity_reflects : Reflects (𝟙 integral) 1 := by
  intro z
  rw [homologyMap_id]
  exact id

/-- 例16.30 の算術部分の比較。全次数で二倍する。 -/
def twiceMap : integral ⟶ integral := 𝟙 _ + 𝟙 _

/-- 例16.30 の算術部分で検査する対。微分 −2 に対して (1,−1) は整数核に入る。 -/
def pair : (block twiceMap 1).ker := by
  refine ⟨(fun _ => 1,fun _ => -1), (mem_ker_block twiceMap 1 _).mpr ⟨(closed 1).property,?_⟩⟩
  change ((fun _ : Fin 1 => (1 : ℤ)) + (fun _ => 1)) =
    (integral.d 0 1).hom (fun _ => -1)
  rw [Three.d_zero]
  change _ = twice *ᵥ (fun _ => -1)
  funext j
  simp [Matrix.mulVec, dotProduct, twice]
  rfl

/-- 定理16.29 の検査で得る類は非零。 -/
theorem obstruction_ne : obstruction twiceMap 1 pair ≠ 0 := class_test.2

/-- 定理16.29 の二倍比較は非零の整数類を零に送る。 -/
theorem twice_not_reflects : ¬ Reflects twiceMap 1 := by
  intro h
  apply obstruction_ne
  apply h
  change homologyMap twiceMap 1 (classOf integral 1 (first twiceMap 1 pair)) = 0
  rw [homologyMap_classOf, classOf_eq_zero_iff]
  refine ⟨pair.val.2,?_⟩
  rw [mapCocycle_val,first_val]
  exact ((mem_ker_block twiceMap 1 pair.val).mp pair.property).2.symm

end SHIGURE.IntegerRegulator.Reflection
