import Formal.SHIGURE.Part5.Diagnostics.MayerExact

/-!
# 定理16.24　式(16.24b) の完全性と比較

## Implementation notes

和集合と交差では命題16.2 の比較を使い、局所項は両領域のコホモロジー比較の直和とする。差制限の誘導射に関する式を定理16.25 で使えるようにする。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

open CategoryTheory.Limits HomologicalComplex CochainComplex
namespace Area
variable (P : Area K T I) (Λ : Type r) [CommRing Λ] (A B : Set T) (n : ℤ)

/-- 定理16.24 の実セルから得た式(16.24b)。両側に二領域のコホモロジーの直和を置く。 -/
theorem exact_sequence :
    Function.Exact (P.toLocal Λ A B n).hom (P.toMeet Λ A B n).hom ∧
    Function.Exact (P.toMeet Λ A B n).hom (P.delta Λ A B n).hom ∧
    Function.Exact (P.delta Λ A B n).hom (P.toLocal Λ A B (n+1)).hom :=
  long_exact_iso (P.short Λ A B) n (P.localIso Λ A B n) (P.localIso Λ A B (n+1))

variable (Q : Area M U I) (m : CellMap K M) (ρ : T → U)
    (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (X Y : Set U)

/-- 定理16.24 の二つの局所比較の直和。 -/
abbrev localMap :=
  biprod.map (homologyMap (P.partMap Q Λ m ρ hm hs hv X) n)
    (homologyMap (P.partMap Q Λ m ρ hm hs hv Y) n)

/-- 定理16.24 の式(16.24b) で和集合からの制限は比較と可換。 -/
theorem toLocal_natural :
    Q.toLocal Λ X Y n ≫ P.localMap Λ n Q m ρ hm hs hv X Y =
      homologyMap (P.partMap Q Λ m ρ hm hs hv (X ∪ Y)) n ≫
        P.toLocal Λ (ρ ⁻¹' X) (ρ ⁻¹' Y) n := by
  have h := (long_natural (P.rowMap Q Λ m ρ hm hs hv X Y) n).1
  rw [rowMap_τ₁, rowMap_τ₂] at h
  rw [toLocal_eq_homologyMap_comp, toLocal_eq_homologyMap_comp]
  unfold localMap localIso
  rw [Category.assoc, ← homologySum_natural, ← Category.assoc, h, Category.assoc]

/-- 定理16.24 の式(16.24b) で交差への差制限は比較と可換。 -/
theorem toMeet_natural :
    Q.toMeet Λ X Y n ≫ homologyMap (P.meetMap Q Λ m ρ hm hs hv X Y) n =
      P.localMap Λ n Q m ρ hm hs hv X Y ≫ P.toMeet Λ (ρ ⁻¹' X) (ρ ⁻¹' Y) n := by
  have h := (long_natural (P.rowMap Q Λ m ρ hm hs hv X Y) n).2
  rw [rowMap_τ₃, rowMap_τ₂] at h
  apply (cancel_epi (Q.localIso Λ X Y n).hom).mp
  rw [toMeet_eq_comp_homologyMap, toMeet_eq_comp_homologyMap]
  unfold localMap
  rw [← Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← homologySum_natural,
    Category.assoc, Iso.hom_inv_id_assoc, h]

/-- 定理16.24 の式(16.24b) で連結射は交差と和集合の比較と可換。 -/
theorem delta_natural :
    Q.delta Λ X Y n ≫ homologyMap (P.partMap Q Λ m ρ hm hs hv (X ∪ Y)) (n+1) =
      homologyMap (P.meetMap Q Λ m ρ hm hs hv X Y) n ≫
        P.delta Λ (ρ ⁻¹' X) (ρ ⁻¹' Y) n :=
  connecting_natural (Q.short Λ X Y) (P.short Λ _ _) (P.rowMap Q Λ m ρ hm hs hv X Y) n

end Area

end SHIGURE.Diagnostic.Gluing
