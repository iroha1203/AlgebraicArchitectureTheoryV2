import Formal.SHIGURE.Part5.Arithmetic.Residue
import Formal.SHIGURE.Part5.Arithmetic.RepairTest

/-!
# 定理C.5　例16.30 の合同条件

## Implementation notes

法4で二倍写像が偶数を回収し奇数を落とすことを検査する。法1では素因数がなく、持ち上げに追加の存在条件を要しない。
-/

open Matrix
noncomputable section
namespace SHIGURE.IntegerRegulator

namespace Example

/-- 定理C.5 の倍写像の例。法4では右辺2に対して代表1を使える。 -/
theorem two_mod_four :
    twice.map (Int.castRingHom (ZMod 4)) *ᵥ (fun _ => 1) = fun _ => 2 := by
  funext i
  simpa [Matrix.mulVec, dotProduct] using
    (show ((-2 : ℤ) : ZMod 4) = 2 by decide)

/-- 定理C.5 の同じ例で、右辺1には法4の解が存在しない。 -/
theorem one_mod_four :
    ¬ ∃ a, twice.map (Int.castRingHom (ZMod 4)) *ᵥ a = fun _ => 1 := by
  rintro ⟨a,h⟩
  have bad : ∀ x : ZMod 4, ((-2 : ℤ) : ZMod 4) * x ≠ 1 := by decide
  apply bad (a 0)
  have e : twice 0 0 = -2 := rfl
  simpa [Matrix.mulVec,dotProduct,e] using congrFun h 0

/-- 定理C.5 の入力の検査。補題C.4 の法での持ち上げが指定した剰余に戻る。 -/
theorem two_lift (p : (modulus twice).primeFactors) :
    let s : Residues (modulus twice) (Fin 1) := fun _ _ => 1
    (crtLift (modulus twice) (by rw [modulus_twice]; decide) s 0 :
      ZMod (primePart (modulus twice) p)) = 1 :=
  crtLift_spec _ _ (fun _ _ => 1) p (0 : Fin 1)

/-- 定理C.5 で法1のときは空の合同条件から零を得る。 -/
theorem one_lift {I : Type*} (s : Residues 1 I) (i : I) :
    crtLift 1 one_ne_zero s i = 0 := by
  unfold crtLift
  rw [Subsingleton.elim ((ZMod.equivPi 1 one_ne_zero).symm _) 0, ZMod.cast_zero]

end Example

end SHIGURE.IntegerRegulator
