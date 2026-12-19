import Formal.SHIGURE.Part5.Diagnostics.CopyTop
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# 例16.23　複製した面の値の差

## Implementation notes

二つの面の三辺が一致するため、辺の微分はその差で消える。この条件だけで差を二次類へ降ろし、新面が一枚だけであることは核の計算まで使わない。
-/

open CategoryTheory HomologicalComplex Finsupp
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Duplicate
open Deformation
variable {K : Cells.{u}} {X : Type u} [Finite X] {T : Type v}

variable (K : Cells.{u}) (Λ : Type r) [CommRing Λ] (π : X → K.F)

/-- 例16.23 の同じ旧面を参照する二面では全ての微分の値が等しい。 -/
theorem d1_equal (x y : X) (h : π x = π y) (a : K.E → Λ) :
    (faces K π).d1 Λ a x = (faces K π).d1 Λ a y := by
  rw [Cells.d1_apply,Cells.d1_apply,(sides π x).1,(sides π x).2.1,(sides π x).2.2,
    (sides π y).1,(sides π y).2.1,(sides π y).2.2,h]

/-- 例16.23 の面の差。面名の一致条件は複製時の縮約から得る。 -/
def difference (x y : X) (h : π x = π y) :
    ((faces K π).cochains Λ).homology 2 →ₗ[Λ] Λ :=
  let c := topClass (faces K π) Λ
  let f : (X → Λ) →ₗ[Λ] Λ := {
    toFun z := z x - z y
    map_add' := fun a b => sub_add_sub_comm (a x) (a y) (b x) (b y) |>.symm
    map_smul' := fun c z => (smul_sub c (z x) (z y)).symm }
  let k : LinearMap.ker c ≤ LinearMap.ker f := by
    intro z hz
    obtain ⟨a,rfl⟩ := (top_zero _ _ z).mp hz
    rw [LinearMap.mem_ker]
    exact sub_eq_zero.mpr (d1_equal K Λ π x y h a)
  ((LinearMap.ker c).liftQ f k).comp
    (c.quotKerEquivOfSurjective (top_surjective _ _)).symm.toLinearMap

/-- 例16.23 の面の差を任意の代表元で計算する。 -/
theorem difference_top (x y : X) (h : π x = π y) (z : X → Λ) :
    difference K Λ π x y h (topClass (faces K π) Λ z) = z x - z y := by
  simp only [difference,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- 例16.23 の新面と旧面は別の名前なので、差は任意の係数値を取る。 -/
theorem difference_surjective (x y : X) (h : π x = π y) (hne : x ≠ y) :
    Function.Surjective (difference K Λ π x y h) := by
  classical
  intro c
  refine ⟨topClass (faces K π) Λ (fun a => if a = x then c else 0),?_⟩
  rw [difference_top,if_pos rfl,if_neg hne.symm,sub_zero]

/-- 例16.23 の比較から来る類は必ず面の差で消える。 -/
theorem difference_compare (x y : X) (h : π x = π y)
    (a : (K.cochains Λ).homology 2) :
    difference K Λ π x y h (compare K Λ π a) = 0 := by
  obtain ⟨z,rfl⟩ := top_surjective K Λ a
  rw [compare_top,difference_top,Function.comp_apply,Function.comp_apply,h,sub_self]

end SHIGURE.Diagnostic.Duplicate
