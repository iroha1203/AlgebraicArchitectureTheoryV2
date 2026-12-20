import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Blocks

/-!
# 定理20.13　Law 値複体と誘導射の有限直和表示

## Implementation notes

定義16.1 の `Family.sumEquiv0`、`sumEquiv1`、`sumEquiv2` は既に各微分と可換する。
ここでは同じ座標で命題16.2 の比較との可換性を示し、各ラベルの H¹ の直和からも
実際の H¹ への線形同値を与える。係数の基底を選んで行列を比較する必要はない。
-/

namespace SHIGURE.LawSupport

open CategoryTheory Diagnostic HomologicalComplex
open scoped DirectSum
universe i u r
noncomputable section
variable {I : Type i} [Finite I] {K N : I → Cells.{u}} {k : Type r} [Field k]
  (φ : ∀ l, (K l).short k ⟶ (N l).short k)

/-- 定理20.13 の比較は零次の直和表示と可換。 -/
theorem map_sum_zero (x : ⨁ l, ((K l).V → k)) :
    (Family.map φ).f 0 (Family.sumEquiv0 K k x) =
      Family.sumEquiv0 N k (DirectSum.lmap (fun l => (φ l).τ₁.hom) x) := by
  funext l
  exact (DirectSum.lmap_apply (fun j => (φ j).τ₁.hom) x l).symm

/-- 定理20.13 の比較は一次の直和表示と可換。 -/
theorem map_sum_one (x : ⨁ l, ((K l).E → k)) :
    (Family.map φ).f 1 (Family.sumEquiv1 K k x) =
      Family.sumEquiv1 N k (DirectSum.lmap (fun l => (φ l).τ₂.hom) x) := by
  funext l
  exact (DirectSum.lmap_apply (fun j => (φ j).τ₂.hom) x l).symm

/-- 定理20.13 の比較は二次の直和表示と可換。 -/
theorem map_sum_two (x : ⨁ l, ((K l).F → k)) :
    (Family.map φ).f 2 (Family.sumEquiv2 K k x) =
      Family.sumEquiv2 N k (DirectSum.lmap (fun l => (φ l).τ₃.hom) x) := by
  funext l
  exact (DirectSum.lmap_apply (fun j => (φ j).τ₃.hom) x l).symm

/-- 定理20.13 の各ラベルの H¹ の直和から Law 値診断の H¹ への線形同値。 -/
def sumH1 (K : I → Cells.{u}) (k : Type r) [Field k] :
    (⨁ l, ↥(((K l).cochains k).homology 1)) ≃ₗ[k] (Family.complex K k).homology 1 := by
  classical
  letI := Fintype.ofFinite I
  exact (DirectSum.linearEquivFunOnFintype k I _).trans (h1Equiv K k).symm

/-- 定理20.13 の H¹ の直和の各成分を射影で復元する。 -/
theorem sumH1_coordinate (K : I → Cells.{u}) (k : Type r) [Field k]
    (x : ⨁ l, ↥(((K l).cochains k).homology 1)) (l : I) :
    coordinate K k l (sumH1 K k x) = x l :=
  congrFun ((h1Equiv K k).apply_symm_apply (fun j => x j)) l

/-- 定理20.13 の比較 F の一次誘導射は各ラベルの一次誘導射の直和に対応する。 -/
theorem sumH1_map (x : ⨁ l, ↥(((K l).cochains k).homology 1)) :
    (homologyMap (Family.map φ) 1).hom (sumH1 K k x) =
      sumH1 N k (DirectSum.lmap (fun l => (homologyMap (Three.map (φ l)) 1).hom) x) := by
  apply (coordinates_bijective N k).1
  funext l
  rw [LinearMap.pi_apply, LinearMap.pi_apply, coordinate_map, sumH1_coordinate,
    sumH1_coordinate]
  exact (DirectSum.lmap_apply (fun i => (homologyMap (Three.map (φ i)) 1).hom) x l).symm

end
end SHIGURE.LawSupport
