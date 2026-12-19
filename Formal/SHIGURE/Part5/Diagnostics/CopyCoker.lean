import Formal.SHIGURE.Part5.Diagnostics.CopyDifference
import Formal.SHIGURE.Part5.Diagnostics.CopyCompare

/-!
# 例16.23　面の差による二次比較の余核

## Implementation notes

新しい名前以外では旧面上の関数をそのまま読める。差が零なら新しい名前でも同じ値を取るので、面関数が縮約の引き戻しである。これを使って余核から係数環への同型を具体的に定める。
-/

open CategoryTheory HomologicalComplex Finsupp
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Duplicate
open Deformation
variable {K : Cells.{u}} {X : Type u} [Finite X] {T : Type v}

variable (K : Cells.{u}) (Λ : Type r) [CommRing Λ] (π : X → K.F) (ι : K.F → X)
    (x : X) (h : Function.LeftInverse π ι) (hx : x ∉ Set.range ι)
    (all : ∀ y, y = x ∨ y ∈ Set.range ι)

/-- 例16.23 の新面と対応する旧面での差を測る写像。 -/
def delta := difference K Λ π x (ι (π x)) (h _).symm

/-- 例16.23 の差を面関数の上で計算する。 -/
theorem delta_top (z : X → Λ) :
    delta K Λ π ι x h (topClass (faces K π) Λ z) = z x - z (ι (π x)) :=
  difference_top _ _ _ _ _ _ _

include hx in
/-- 例16.23 の差の全射性。複製名が旧名と異なることを使う。 -/
theorem delta_surjective : Function.Surjective (delta K Λ π ι x h) :=
  difference_surjective K Λ π x (ι (π x)) (h _).symm
    (fun e => hx ⟨π x,e.symm⟩)

include all in
/-- 例16.23 の差の核は比較の像。全ての名前が旧名または新面であることを使う。 -/
theorem range_compare :
    LinearMap.range (compare K Λ π) = LinearMap.ker (delta K Λ π ι x h) := by
  ext c
  constructor
  · rintro ⟨b,rfl⟩
    exact difference_compare K Λ π x (ι (π x)) (h _).symm b
  · obtain ⟨z,rfl⟩ := top_surjective _ _ c
    rw [LinearMap.mem_ker,delta_top,sub_eq_zero]
    intro hz
    refine ⟨topClass K Λ (z ∘ ι),?_⟩
    rw [compare_top]
    apply congrArg
    funext y
    change z (ι (π y)) = z y
    rcases all y with rfl | ⟨b,rfl⟩
    · exact hz.symm
    · rw [h b]

/-- 例16.23 の二次比較の余核を係数環自身と同一視する。 -/
def coker :
    (((faces K π).cochains Λ).homology 2 ⧸ LinearMap.range (compare K Λ π)) ≃ₗ[Λ] Λ :=
  (Submodule.quotEquivOfEq _ _ (range_compare K Λ π ι x h all)).trans
    ((delta K Λ π ι x h).quotKerEquivOfSurjective (delta_surjective K Λ π ι x h hx))

/-- 例16.23 の余核同型は指定された二つの値の差を返す。 -/
theorem coker_top (z : X → Λ) :
    coker K Λ π ι x h hx all
      (Submodule.Quotient.mk (topClass (faces K π) Λ z)) = z x - z (ι (π x)) := by
  rw [coker,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk,delta_top]

end SHIGURE.Diagnostic.Duplicate
