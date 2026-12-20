import Formal.SHIGURE.Part5.Geometry.JumpRise
import Formal.SHIGURE.Part5.Geometry.JumpValues

/-!
# 例16.11　増加例の余核と零点の診断の同定

## Implementation notes

命題16.10 の和集合の座標と、零点で合流したラベルの座標を同じ向きの一周和で比較する。
この同定を連結射に適用して、新しい類がどの余核から生じるかを指定する。
-/

open SHIGURE.Diagnostic.Gluing
noncomputable section
namespace SHIGURE.Diagnostic.Jump

variable {W : Type*} [Zero W] (t : W) (ht : t ≠ 0) (Λ : Type*) [CommRing Λ]

local notation "A" => riseRegion t false
local notation "B" => riseRegion t true
local notation "M" => Area.meet (riseArea t) A B

/-- 例16.11 の非零点の二領域の和集合を、零点における診断の一つの周期と同定する。 -/
def riseMerged : (diagram (rising (0 : W))).H Λ 1 ≃ₗ[Λ]
    (((riseArea t).part (A ∪ B)).complex Λ).homology 1 :=
  (riseZero (0 : W) Λ rfl).trans (unitPeriodEquiv _ Λ (full_rise_union t ht)).symm

/-- 例16.11 の非零点の余核と零点の一次診断。診断係数は任意の可換環でよい。 -/
def riseCokernelAtZero :
    (((M).complex Λ).homology 0 ⧸ LinearMap.range ((riseArea t).toMeet Λ A B 0).hom) ≃ₗ[Λ]
      (diagram (rising (0 : W))).H Λ 1 :=
  (riseCokernelEquiv t ht Λ).trans (riseZero (0 : W) Λ rfl).symm

/-- 例16.11 の零点に現れる類は和集合上で命題16.10 の連結射の像と一致する。 -/
theorem riseMerged_cokernel (z : ((M).complex Λ).homology 0) :
    riseMerged t ht Λ (riseCokernelAtZero t ht Λ (Submodule.Quotient.mk z)) =
      ((riseArea t).delta Λ A B 0).hom z := by
  rw [riseMerged, riseCokernelAtZero, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, riseCokernelEquiv_mk, LinearEquiv.symm_apply_apply]

end SHIGURE.Diagnostic.Jump
