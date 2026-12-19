import Formal.SHIGURE.Part5.Diagnostics.SplitMap
import Formal.SHIGURE.Part5.Diagnostics.SplitLost

/-!
# 定理16.25　式(16.25a) の各項への有限直和の適用

## Implementation notes

各ラベルについて同じ差制限と比較を用いる。Z は局所同型で余核へ移す前の部分空間のまま射影するため、ここでは局所比較の逆を仮定しない。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
open HomologicalComplex Global Defect CategoryTheory.Limits
namespace Area
variable (P : Area K T I) (Q : Area M U I) (k : Type r) [Field k]
    (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (A B : Set U)

/-- 式(16.25a) の左端の核の成分射影。 -/
abbrev kerQCoord (l : I) := kerMap _ _ _ _ (P.coord_q Q k m ρ hm hs hv A B l)

/-- 式(16.25a) の大域比較の核の成分射影。 -/
abbrev kerUCoord (l : I) := kerMap _ _ _ _ (P.coord_one Q k m ρ hm hs hv (A ∪ B) l)

/-- 式(16.25a) の q の余核の成分射影。 -/
abbrev cokerQCoord (l : I) :
    Coker (P.qMap Q k m ρ hm hs hv A B) →ₗ[k]
      Coker ((P.single l).qMap (Q.single l) k m ρ hm hs (fun j => hv j.val) A B) :=
  quotMap _ _ _ _ (P.coord_q Q k m ρ hm hs hv A B l)

/-- 式(16.25a) の大域比較の余核の成分射影。 -/
abbrev cokerUCoord (l : I) :
    Coker (P.comparisonOne Q k m ρ hm hs hv (A ∪ B)) →ₗ[k]
      Coker ((P.single l).comparisonOne (Q.single l) k m ρ hm hs (fun j => hv j.val) (A ∪ B)) :=
  quotMap _ _ _ _ (P.coord_one Q k m ρ hm hs hv (A ∪ B) l)

/-- 式(16.25a) の Z の成分射影。 -/
abbrev lostCoord := lostMap _ _ _ _ _ _ _ (Q.coord_diff k A B 1) (P.coord_meet Q k m ρ hm hs hv A B 1)

variable [Finite I]

/-- 式(16.25a) の q の核は各成分の核の有限直和。 -/
theorem kerQCoord_bijective :
    Function.Bijective (LinearMap.pi (P.kerQCoord Q k m ρ hm hs hv A B)) :=
  kerMap_pi_bijective _ _ _ _ (P.coord_q Q k m ρ hm hs hv A B)
    (Q.qCoord_bijective k A B) (P.qCoord_bijective k (ρ ⁻¹' A) (ρ ⁻¹' B))

/-- 式(16.25a) の大域比較の核は各成分の核の有限直和。 -/
theorem kerUCoord_bijective :
    Function.Bijective (LinearMap.pi (P.kerUCoord Q k m ρ hm hs hv A B)) :=
  kerMap_pi_bijective _ _ _ _ (P.coord_one Q k m ρ hm hs hv (A ∪ B))
    ((Q.part (A ∪ B)).coord_bijective k 1) ((P.part (ρ ⁻¹' (A ∪ B))).coord_bijective k 1)

/-- 式(16.25a) の q の余核は各成分の余核の有限直和。 -/
theorem cokerQCoord_bijective :
    Function.Bijective (LinearMap.pi (P.cokerQCoord Q k m ρ hm hs hv A B)) :=
  quotMap_pi_bijective _ _ _ _ (P.coord_q Q k m ρ hm hs hv A B)
    (Q.qCoord_bijective k A B) (P.qCoord_bijective k (ρ ⁻¹' A) (ρ ⁻¹' B))

/-- 式(16.25a) の大域比較の余核は各成分の余核の有限直和。 -/
theorem cokerUCoord_bijective :
    Function.Bijective (LinearMap.pi (P.cokerUCoord Q k m ρ hm hs hv A B)) :=
  quotMap_pi_bijective _ _ _ _ (P.coord_one Q k m ρ hm hs hv (A ∪ B))
    ((Q.part (A ∪ B)).coord_bijective k 1) ((P.part (ρ ⁻¹' (A ∪ B))).coord_bijective k 1)

/-- 式(16.25a) の Z は各成分の Z の有限直和。 -/
theorem lostCoord_bijective :
    Function.Bijective (LinearMap.pi (P.lostCoord Q k m ρ hm hs hv A B)) :=
  lostMap_pi_bijective _ _ _ _ _ _ _ (Q.coord_diff k A B 1) (P.coord_meet Q k m ρ hm hs hv A B 1)
    (Q.localSelect_bijective k A B 1).2 ((Q.meet A B).coord_bijective k 1)
    ((P.meet (ρ ⁻¹' A) (ρ ⁻¹' B)).coord_bijective k 1).1

end Area

end SHIGURE.Diagnostic.Gluing
