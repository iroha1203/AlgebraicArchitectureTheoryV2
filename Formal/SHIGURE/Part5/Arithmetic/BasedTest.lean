import Formal.SHIGURE.Part5.Arithmetic.Based
import Formal.SHIGURE.Part5.Arithmetic.RepairTest

/-!
# 補題C.4　整数微分の像と実際の類

## Implementation notes

例16.30 の一成分を短複体の微分にする。二つの整数で像に入る場合と入らない場合を同じ整数基底と同じコホモロジーで比較する。
-/

open Matrix CategoryTheory
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic
open CategoryTheory.ShortComplex

namespace Example

/-- 例16.30 の微分と零写像から作る短複体。 -/
def row : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom twice.mulVecLin)
    (0 : ModuleCat.of ℤ (Fin 1 → ℤ) ⟶ ModuleCat.of ℤ (Fin 1 → ℤ)) (by simp)

/-- 例16.30 の一成分の複体。 -/
abbrev integral := Three.complex row

/-- 例16.30 の標準基底での微分の行列。 -/
theorem matrix_twice :
    differential integral 1 (Pi.basisFun ℤ (Fin 1)) (Pi.basisFun ℤ (Fin 1)) = twice := by
  ext i j
  rw [differential_apply]
  change ((integral.d 0 1).hom (Pi.basisFun ℤ (Fin 1) j)) i = _
  rw [Three.d_zero]
  change (twice *ᵥ Pi.basisFun ℤ (Fin 1) j) i = _
  simp [Pi.basisFun_apply, Matrix.mulVec, dotProduct, Subsingleton.elim j (0 : Fin 1)]

/-- 例16.30 の任意の整数は次の微分で消える。 -/
def closed (z : ℤ) : LinearMap.ker (integral.d 1 (1+1)).hom :=
  ⟨fun _ => z,by
    change (integral.d 1 2).hom (fun _ => z) = 0
    rw [Three.d_one]
    rfl⟩

/-- 補題C.4 の整数像判定を例16.30 の二つの元に適用する。 -/
theorem class_test :
    classOf integral 1 (closed 2) = 0 ∧ classOf integral 1 (closed 1) ≠ 0 := by
  let b := Pi.basisFun ℤ (Fin 1)
  rw [class_zero_iff_matrix integral 1 b b, ne_eq, class_zero_iff_matrix integral 1 b b,
    matrix_twice]
  exact ⟨has_solution,no_solution⟩

end Example

end SHIGURE.IntegerRegulator
