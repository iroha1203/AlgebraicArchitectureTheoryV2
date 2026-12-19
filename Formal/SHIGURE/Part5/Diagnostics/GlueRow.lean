import Formal.SHIGURE.Part5.Diagnostics.GlueMap
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# 定理16.24　二つの制限と差制限

## Implementation notes

複体としての合成を計算するため、交差の両側でセル名を保つ射を使う。点の射影が違うので map_congr で名前の一致を使う。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

open CategoryTheory.Limits
namespace Area
variable (P : Area K T I) (Λ : Type r) [CommRing Λ] (A B : Set T)

/-- 式(16.24a) の和集合から各領域への制限。 -/
def res {C D : Set T} (h : C ⊆ D) :
    (P.part D).complex Λ ⟶ (P.part C).complex Λ :=
  (P.part C).map (P.part D) Λ (CellMap.identity K) id (CellMap.compatible_identity K)
    ((CellMap.maps_identity P.support).restrict h) (fun l => Set.mapsTo_id (P.values l))

/-- 定理16.24 の交差から第1領域への支持の射影。 -/
theorem fst_support : (CellMap.identity K).MapsSupport Prod.fst
    (P.meet A B).support (P.part A).support where
  vertex _ _ h := h.1
  edge _ _ e := by cases Option.some.inj e; exact fun _ h => h.1
  face _ _ e := by cases Option.some.inj e; exact fun _ h => h.1

/-- 定理16.24 の第1領域から実セル交差への制限。 -/
def fstRes : (P.part A).complex Λ ⟶ (P.meet A B).complex Λ :=
  (P.meet A B).map (P.part A) Λ (CellMap.identity K) Prod.fst
    (CellMap.compatible_identity K) (P.fst_support A B) (fun _ _ h => h.1)

/-- 定理16.24 の交差から第2領域への支持の射影。 -/
theorem snd_support : (CellMap.identity K).MapsSupport Prod.snd
    (P.meet A B).support (P.part B).support where
  vertex _ _ h := h.2
  edge _ _ e := by cases Option.some.inj e; exact fun _ h => h.2
  face _ _ e := by cases Option.some.inj e; exact fun _ h => h.2

/-- 定理16.24 の第2領域から実セル交差への制限。 -/
def sndRes : (P.part B).complex Λ ⟶ (P.meet A B).complex Λ :=
  (P.meet A B).map (P.part B) Λ (CellMap.identity K) Prod.snd
    (CellMap.compatible_identity K) (P.snd_support A B) (fun _ _ h => h.2)

/-- 式(16.24a) の和集合からの制限は交差上で一致する。 -/
theorem res_meet :
    P.res Λ (Set.subset_union_left (s := A) (t := B)) ≫ P.fstRes Λ A B =
      P.res Λ (Set.subset_union_right (s := A) (t := B)) ≫ P.sndRes Λ A B := by
  unfold res fstRes sndRes
  rw [← map_comp, ← map_comp]
  apply map_congr
  rfl

/-- 式(16.24a) の複体の列。右の射は第一の制限から第二の制限を引く。 -/
def row : ShortComplex (CochainComplex (ModuleCat.{max u i r} Λ) ℤ) :=
  ShortComplex.mk
    (biprod.lift (P.res Λ (show A ⊆ A ∪ B from Set.subset_union_left))
      (P.res Λ (show B ⊆ A ∪ B from Set.subset_union_right)))
    (biprod.desc (P.fstRes Λ A B) (-P.sndRes Λ A B)) (by
      rw [biprod.lift_desc, Preadditive.comp_neg,P.res_meet,add_neg_cancel])

/-- 定理16.24 の制限を支持の包含による比較として読む。 -/
theorem res_eq {C D : Set T} (h : C ⊆ D) :
    P.res Λ h = (P.part C).map (P.part D) Λ (CellMap.identity K) id
      (CellMap.compatible_identity K) ((CellMap.maps_identity P.support).restrict h)
      (fun l => Set.mapsTo_id (P.values l)) := rfl

/-- 定理16.24 の交差への第1制限を射影による比較として読む。 -/
theorem fstRes_eq :
    P.fstRes Λ A B = (P.meet A B).map (P.part A) Λ (CellMap.identity K) Prod.fst
      (CellMap.compatible_identity K) (P.fst_support A B) (fun _ _ h => h.1) := rfl

/-- 定理16.24 の交差への第2制限を射影による比較として読む。 -/
theorem sndRes_eq :
    P.sndRes Λ A B = (P.meet A B).map (P.part B) Λ (CellMap.identity K) Prod.snd
      (CellMap.compatible_identity K) (P.snd_support A B) (fun _ _ h => h.2) := rfl

/-- 式(16.24a) の左の射は二つの制限の組。 -/
theorem row_f : (P.row Λ A B).f =
    biprod.lift (P.res Λ (show A ⊆ A ∪ B from Set.subset_union_left))
      (P.res Λ (show B ⊆ A ∪ B from Set.subset_union_right)) := rfl

/-- 式(16.24a) の右の射は交差への差制限。 -/
theorem row_g : (P.row Λ A B).g = biprod.desc (P.fstRes Λ A B) (-P.sndRes Λ A B) := rfl

end Area

end SHIGURE.Diagnostic.Gluing
