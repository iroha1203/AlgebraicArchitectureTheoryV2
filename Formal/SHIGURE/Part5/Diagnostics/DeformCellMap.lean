import Formal.SHIGURE.Part5.Diagnostics.DeformSquare
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonSupport

/-!
# 定理16.22　命題16.2 のセル対応による鎖写像

## Implementation notes

退化する辺・面は零基底に送る。命題16.2 の push そのものを鎖写像の三成分に使うことで、双対を取るときに異なる座標を比較する必要がなくなる。
-/

universe u v w r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M K' L' M' : Cells.{u}} {Λ : Type r} [CommRing Λ]

open Finsupp

/-- 定理16.22 で用いる命題16.2 の原始セル対応の鎖写像。 -/
def fromMap (m : CellMap K L) (hm : m.Compatible) (Λ : Type r) [CommRing Λ] : Chain K L Λ where
  v := CellMap.push Λ (some ∘ m.v)
  e := CellMap.push Λ m.e
  f := CellMap.push Λ m.f
  comm₁ := LinearMap.congr_fun (m.boundary1_push Λ hm)
  comm₂ := LinearMap.congr_fun (m.boundary2_push Λ hm)

/-- 定理16.22 の原始比較の三つの基底式。 -/
theorem fromMap_single (m : CellMap K L) (hm : m.Compatible) (Λ : Type r) [CommRing Λ] :
    (∀ x, (fromMap m hm Λ).v (single x 1) = single (m.v x) 1) ∧
    (∀ a, (fromMap m hm Λ).e (single a 1) = CellMap.atom Λ (m.e a)) ∧
    (∀ g, (fromMap m hm Λ).f (single g 1) = CellMap.atom Λ (m.f g)) :=
  ⟨fun x => CellMap.push_single Λ (some ∘ m.v) x,CellMap.push_single _ _,CellMap.push_single _ _⟩

/-- 定理16.22 の原始比較を判定するため、全ての基底で像を比較すればよい。 -/
theorem fromMap_ext (a : Chain K L Λ) (m : CellMap K L) (hm : m.Compatible)
    (v : ∀ x, a.v (single x 1) = single (m.v x) 1)
    (e : ∀ x, a.e (single x 1) = CellMap.atom Λ (m.e x))
    (f : ∀ x, a.f (single x 1) = CellMap.atom Λ (m.f x)) :
    a = fromMap m hm Λ :=
  Chain.ext_maps
    (on_basis _ _ fun x => (v x).trans ((fromMap_single m hm Λ).1 x).symm)
    (on_basis _ _ fun x => (e x).trans ((fromMap_single m hm Λ).2.1 x).symm)
    (on_basis _ _ fun x => (f x).trans ((fromMap_single m hm Λ).2.2 x).symm)

/-- 定理16.22 の原始セル対応の双対は命題16.2 の短複体射の零延長。 -/
theorem fromMap_pull (m : CellMap K L) (hm : m.Compatible) (Λ : Type r) [CommRing Λ] :
    (fromMap m hm Λ).pull = Three.map (m.shortMap Λ hm) := rfl

end SHIGURE.Diagnostic.Deformation
