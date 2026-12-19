import Formal.SHIGURE.Part5.Diagnostics.GlueComparison
import Formal.SHIGURE.Part5.Diagnostics.GlueRow

/-!
# 定理16.24　実セルの短複体の比較

## Implementation notes

命題16.2 の比較と各制限の合成をセル対応まで戻して照合する。
実セル交差の二つの射影について別々に可換性を示せば、直和の入射上で
差制限の負号も追跡できる。これらの等式から mathlib の短複体の射を作り、
長完全列の自然性に直接使える形にする。定義16.1 の可換環係数で構成できる。
-/

open CategoryTheory CategoryTheory.Limits

universe u v w i r

noncomputable section

namespace SHIGURE.Diagnostic.Gluing.Area

variable {K M : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
    (P : Area K T I) (Q : Area M U I) (Λ : Type r) [CommRing Λ]
    (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (A B : Set U)

/-- 式(16.24a) の左の正方形に用いる `partMap` の可換性。
命題16.2 の比較条件とラベル保存を包含とその逆像に制限する。 -/
theorem partMap_res {C D : Set U} (h : C ⊆ D) :
    P.partMap Q Λ m ρ hm hs hv D ≫ P.res Λ (Set.preimage_mono h) =
      Q.res Λ h ≫ P.partMap Q Λ m ρ hm hs hv C := by
  rw [partMap_eq, res_eq, res_eq, partMap_eq, ← map_comp, ← map_comp]
  apply map_congr
  rw [CellMap.identity_thenMap, CellMap.thenMap_identity]

/-- 式(16.24a) の第一の制限と比較の可換性。
命題16.2 の支持整合とラベル保存を実セル交差の第一の点に使う。 -/
theorem partMap_fstRes :
    P.partMap Q Λ m ρ hm hs hv A ≫ P.fstRes Λ (ρ ⁻¹' A) (ρ ⁻¹' B) =
      Q.fstRes Λ A B ≫ P.meetMap Q Λ m ρ hm hs hv A B := by
  rw [partMap_eq, fstRes_eq, fstRes_eq, meetMap_eq, ← map_comp, ← map_comp]
  apply map_congr
  rw [CellMap.identity_thenMap, CellMap.thenMap_identity]

/-- 式(16.24a) の第二の制限と比較の可換性。
命題16.2 の支持整合とラベル保存を実セル交差の第二の点に使う。 -/
theorem partMap_sndRes :
    P.partMap Q Λ m ρ hm hs hv B ≫ P.sndRes Λ (ρ ⁻¹' A) (ρ ⁻¹' B) =
      Q.sndRes Λ A B ≫ P.meetMap Q Λ m ρ hm hs hv A B := by
  rw [partMap_eq, sndRes_eq, sndRes_eq, meetMap_eq, ← map_comp, ← map_comp]
  apply map_congr
  rw [CellMap.identity_thenMap, CellMap.thenMap_identity]

/-- 定理16.24 の式(16.24a) を結ぶ短複体の射。命題16.2 のセル条件と支持整合、
ラベル保存を使う。Law 値入力では `Input.maps_label` がラベル保存を与える。 -/
def rowMap : Q.row Λ A B ⟶ P.row Λ (ρ ⁻¹' A) (ρ ⁻¹' B) where
  τ₁ := P.partMap Q Λ m ρ hm hs hv (A ∪ B)
  τ₂ := biprod.map (P.partMap Q Λ m ρ hm hs hv A) (P.partMap Q Λ m ρ hm hs hv B)
  τ₃ := P.meetMap Q Λ m ρ hm hs hv A B
  comm₁₂ := by
    rw [row_f, row_f]
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
      exact P.partMap_res Q Λ m ρ hm hs hv (show A ⊆ A ∪ B from Set.subset_union_left)
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
      exact P.partMap_res Q Λ m ρ hm hs hv (show B ⊆ A ∪ B from Set.subset_union_right)
  comm₂₃ := by
    rw [row_g, row_g]
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
      exact P.partMap_fstRes Q Λ m ρ hm hs hv A B
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp, partMap_sndRes]

/-- 式(16.24a) の `rowMap` の左成分。命題16.2 の比較を和集合へ制限する。 -/
theorem rowMap_τ₁ :
    (P.rowMap Q Λ m ρ hm hs hv A B).τ₁ = P.partMap Q Λ m ρ hm hs hv (A ∪ B) := rfl

/-- 式(16.24a) の `rowMap` の中央成分。命題16.2 の各領域の比較の直和を取る。 -/
theorem rowMap_τ₂ :
    (P.rowMap Q Λ m ρ hm hs hv A B).τ₂ =
      biprod.map (P.partMap Q Λ m ρ hm hs hv A) (P.partMap Q Λ m ρ hm hs hv B) := rfl

/-- 式(16.24a) の `rowMap` の右成分。命題16.2 の比較を実セル交差へ制限する。 -/
theorem rowMap_τ₃ :
    (P.rowMap Q Λ m ρ hm hs hv A B).τ₃ = P.meetMap Q Λ m ρ hm hs hv A B := rfl

end SHIGURE.Diagnostic.Gluing.Area
