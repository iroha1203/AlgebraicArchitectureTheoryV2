import Formal.SHIGURE.Part5.Operations.CoverRestrict

/-!
# 構成16.12　定理12.5 の局所持ち上げ

## Implementation notes

各交差の状態を原点で係数群に同定する。大域状態には原点を仮定できないため、作用は交差の図式に限る。係数の制限は線形、状態の制限はアフィンである。
-/

open CategoryTheory Opposite TopologicalSpace
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) {M : Type u} [AddCommGroup M] (ξ : K.E → M)
open Cech
variable (h : Simple K)
variable {A B C : Region (star K)}

/-- 構成16.12 の平行移動と制限の可換性。原点の差は移動前後で同じである。 -/
theorem affineRes_add (i : A ≤ B) (a q : sections (starCoeff K M) B) :
    affineRes K ξ h i (a + q) = res (starCoeff K M) i a + affineRes K ξ h i q := by
  funext t
  obtain ⟨⟨x,hx⟩⟩ := t
  change _ = res (starCoeff K M) i a ⟨⟨x,hx⟩⟩ + affineRes K ξ h i q ⟨⟨x,hx⟩⟩
  rw [affineRes_apply K ξ h i (a + q) x hx,starCoeff_res,affineRes_apply K ξ h i q x hx]
  change (a _ + q _) + _ - _ = _
  rw [add_assoc, add_sub_assoc]

/-- 構成16.12 の定理12.5 への入力。単純性を用いた交差の座標で局所作用を与える。 -/
def starLifts (h : Simple K) : Lifts (starCoeff K M) where
  P := {
    obj := fun A => sections (starCoeff K M) A.unop
    map := fun i => affineRes K ξ h (leOfHom i.unop)
    map_id := fun _ => funext (affineRes_id K ξ h)
    map_comp := fun i j => funext fun x =>
      (affineRes_comp K ξ h (leOfHom j.unop) (leOfHom i.unop) x).symm }
  torsor A := inferInstanceAs (AddTorsor (sections (starCoeff K M) A) (sections (starCoeff K M) A))
  empty := starCoeff_empty K M
  compatible := fun i a q => affineRes_add K ξ h i a q

/-- 構成16.12 で定理12.5 の局所制限をアフィン制限として計算する。 -/
theorem starLifts_restrict (i : A ≤ B) (q : sections (starCoeff K M) B) :
    (starLifts K ξ h).restrict i q = affineRes K ξ h i q := rfl

end SHIGURE.Diagnostic.Operation
