import Formal.SHIGURE.Part5.Diagnostics.SplitLabel

/-!
# 定理16.25　Mayer–Vietoris 列の Law 値成分への射影

## Implementation notes

式(16.24a) の和集合、両領域、実セル交差に同じラベルへの制限を適用する。
連結射を成分ごとに作り直すと持ち上げの選択を照合する必要があるため、
短複体の射を作り、定理16.24 の連結射の自然性を使う。
rowSelect の simps は三射を制限とその双積に簡約する。
式(16.24b) の局所項では `homologySum_natural` によって二つの誘導射の直和へ移す。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v i r

noncomputable section

namespace SHIGURE.Diagnostic.Gluing.Area

variable {K : Cells.{u}} {T : Type v} {I : Type i}
    (P : Area K T I) (k : Type r) [Field k] (A B : Set T) (n : ℤ) (l : I)

/-- 定理16.25 の成分別適用に使う式(16.24a) の射。
§16.9 の体と二領域を固定し、各制限での可換性は命題16.2 の `map_select` から得る。 -/
@[simps τ₁ τ₂ τ₃]
def rowSelect : P.row k A B ⟶ (P.single l).row k A B where
  τ₁ := (P.part (A ∪ B)).select k l
  τ₂ := biprod.map ((P.part A).select k l) ((P.part B).select k l)
  τ₃ := (P.meet A B).select k l
  comm₁₂ := by
    rw [row_f, row_f]
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst,
        biprod.lift_fst_assoc, res_eq, res_eq, map_select]
      rfl
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd,
        biprod.lift_snd_assoc, res_eq, res_eq, map_select]
      rfl
  comm₂₃ := by
    rw [row_g, row_g]
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc,
        fstRes_eq, fstRes_eq, map_select]
      rfl
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp, sndRes_eq, sndRes_eq, map_select]
      rfl

/-- 定理16.25 の局所項の成分射影。§16.9 の体と二領域に対し、
式(16.24b) の次数で両領域のラベル射影の直和を取る。 -/
abbrev localSelect :=
  biprod.map (homologyMap ((P.part A).select k l) n) (homologyMap ((P.part B).select k l) n)

/-- 定理16.25 の成分別適用を支える `toLocal` の可換性。
§16.9 の体と二領域から作った `rowSelect` の左の正方形を使う。 -/
theorem toLocal_select :
    P.toLocal k A B n ≫ P.localSelect k A B n l =
      homologyMap ((P.part (A ∪ B)).select k l) n ≫ (P.single l).toLocal k A B n := by
  have h := (long_natural (P.rowSelect k A B l) n).1
  rw [rowSelect_τ₁, rowSelect_τ₂] at h
  change (homologyMap (P.row k A B).f n ≫ (P.localIso k A B n).hom) ≫ _ =
    _ ≫ homologyMap ((P.single l).row k A B).f n ≫ ((P.single l).localIso k A B n).hom
  rw [Category.assoc, ← homologySum_natural, ← Category.assoc]
  erw [h, Category.assoc]

/-- 定理16.25 の成分別適用を支える `toMeet` の可換性。
§16.9 の体と二領域から作った `rowSelect` の右の正方形を使う。 -/
theorem toMeet_select :
    P.toMeet k A B n ≫ homologyMap ((P.meet A B).select k l) n =
      P.localSelect k A B n l ≫ (P.single l).toMeet k A B n := by
  have h := (long_natural (P.rowSelect k A B l) n).2
  rw [rowSelect_τ₃, rowSelect_τ₂] at h
  apply (cancel_epi (P.localIso k A B n).hom).mp
  change _ ≫ ((P.localIso k A B n).inv ≫ homologyMap (P.row k A B).g n) ≫ _ =
    _ ≫ _ ≫ ((P.single l).localIso k A B n).inv ≫ homologyMap ((P.single l).row k A B).g n
  rw [← Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← homologySum_natural,
    Category.assoc]
  erw [Iso.hom_inv_id_assoc]
  exact h

/-- 定理16.25 の成分別適用を支える `delta` の可換性。
§16.9 の体と二領域に対し、両行の短完全性は定理16.24 の `short` から得る。 -/
theorem delta_select :
    P.delta k A B n ≫ homologyMap ((P.part (A ∪ B)).select k l) (n+1) =
      homologyMap ((P.meet A B).select k l) n ≫ (P.single l).delta k A B n :=
  connecting_natural (P.short k A B) ((P.single l).short k A B) (P.rowSelect k A B l) n

end SHIGURE.Diagnostic.Gluing.Area
