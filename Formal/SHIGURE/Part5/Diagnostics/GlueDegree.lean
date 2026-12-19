import Formal.SHIGURE.Part5.Diagnostics.GlueRow
import Formal.SHIGURE.Part5.Diagnostics.GlueCoords
import Formal.SHIGURE.Part5.Diagnostics.GlueProd
import Formal.SHIGURE.Part5.Diagnostics.GlueExact

/-!
# 定理16.24　制限と差制限の次数ごとの完全性

## Implementation notes

直和の二つの射影で座標を取り、同じ名前のセルで評価して関数の貼り合わせに帰着する。次数ごとに微分が異なるので、切断に微分との可換性を要求しない。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

open CategoryTheory.Limits HomologicalComplex
namespace Area
variable (P : Area K T I) (Λ : Type r) [CommRing Λ] (A B : Set T)

/-- 式(16.24a) で 0 次の包含は制限の対。 -/
theorem row_f_zero (z : ((P.part (A ∪ B)).complex Λ).X 0) :
    prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 0 ((P.row Λ A B).f.f 0 z) =
      diagonal P.support.v A B P.values Λ z := by
  erw [row_f, prodEquiv_lift, res_eq, res_eq]
  apply Prod.ext
  · funext l x
    rw [diagonal_fst_apply]
    exact map_zero_apply _ _ _ _ _ _ _ _ _ _ rfl
  · funext l x
    rw [diagonal_snd_apply]
    exact map_zero_apply _ _ _ _ _ _ _ _ _ _ rfl

/-- 式(16.24a) で 0 次の差制限は二つの値の差。 -/
theorem row_g_zero (z : (P.row Λ A B).X₂.X 0) :
    (P.row Λ A B).g.f 0 z =
      diff P.support.v A B P.values Λ (prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 0 z) := by
  erw [row_g, desc_prodEquiv, fstRes_eq, sndRes_eq]
  funext l x
  rw [diff_apply]
  exact congrArg₂ (fun a b : Λ => a - b) (map_zero_apply _ _ _ _ _ _ _ _ _ _ rfl)
    (map_zero_apply _ _ _ _ _ _ _ _ _ _ rfl)

/-- 式(16.24a) の 0 次で、交差から第一領域への零延長が差制限の線形切断となる。 -/
theorem row_g_zero_section (z : ((P.meet A B).complex Λ).X 0) :
    (P.row Λ A B).g.f 0
      ((prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 0).symm
        (zeroExtend P.support.v A B P.values Λ z)) = z := by
  rw [row_g_zero, LinearEquiv.apply_symm_apply, diff_zeroExtend]

/-- 式(16.24a) の0次での短完全性。各ラベルの頂点上で評価する。 -/
theorem short_zero :
    ((P.row Λ A B).map (eval _ _ 0)).ShortExact := by
  exact short_of_coordinates P.support.v A B P.values Λ
    (prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 0)
    (f := (P.row Λ A B).f.f 0) (g := (P.row Λ A B).g.f 0)
    (HomologicalComplex.congr_hom (P.row Λ A B).zero 0)
    (P.row_f_zero Λ A B) (P.row_g_zero Λ A B)

/-- 式(16.24a) で 1 次の包含は制限の対。 -/
theorem row_f_one (z : ((P.part (A ∪ B)).complex Λ).X 1) :
    prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 1 ((P.row Λ A B).f.f 1 z) =
      diagonal P.support.e A B P.values Λ z := by
  erw [row_f, prodEquiv_lift, res_eq, res_eq]
  apply Prod.ext
  · funext l x
    rw [diagonal_fst_apply]
    exact map_one_apply _ _ _ _ _ _ _ _ _ _ rfl
  · funext l x
    rw [diagonal_snd_apply]
    exact map_one_apply _ _ _ _ _ _ _ _ _ _ rfl

/-- 式(16.24a) で 1 次の差制限は二つの値の差。 -/
theorem row_g_one (z : (P.row Λ A B).X₂.X 1) :
    (P.row Λ A B).g.f 1 z =
      diff P.support.e A B P.values Λ (prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 1 z) := by
  erw [row_g, desc_prodEquiv, fstRes_eq, sndRes_eq]
  funext l x
  rw [diff_apply]
  exact congrArg₂ (fun a b : Λ => a - b) (map_one_apply _ _ _ _ _ _ _ _ _ _ rfl)
    (map_one_apply _ _ _ _ _ _ _ _ _ _ rfl)

/-- 式(16.24a) の 1 次で、交差から第一領域への零延長が差制限の線形切断となる。 -/
theorem row_g_one_section (z : ((P.meet A B).complex Λ).X 1) :
    (P.row Λ A B).g.f 1
      ((prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 1).symm
        (zeroExtend P.support.e A B P.values Λ z)) = z := by
  rw [row_g_one, LinearEquiv.apply_symm_apply, diff_zeroExtend]

/-- 式(16.24a) の1次での短完全性。各ラベルの辺上で評価する。 -/
theorem short_one :
    ((P.row Λ A B).map (eval _ _ 1)).ShortExact := by
  exact short_of_coordinates P.support.e A B P.values Λ
    (prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 1)
    (f := (P.row Λ A B).f.f 1) (g := (P.row Λ A B).g.f 1)
    (HomologicalComplex.congr_hom (P.row Λ A B).zero 1)
    (P.row_f_one Λ A B) (P.row_g_one Λ A B)

/-- 式(16.24a) で 2 次の包含は制限の対。 -/
theorem row_f_two (z : ((P.part (A ∪ B)).complex Λ).X 2) :
    prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 2 ((P.row Λ A B).f.f 2 z) =
      diagonal P.support.f A B P.values Λ z := by
  erw [row_f, prodEquiv_lift, res_eq, res_eq]
  apply Prod.ext
  · funext l x
    rw [diagonal_fst_apply]
    exact map_two_apply _ _ _ _ _ _ _ _ _ _ rfl
  · funext l x
    rw [diagonal_snd_apply]
    exact map_two_apply _ _ _ _ _ _ _ _ _ _ rfl

/-- 式(16.24a) で 2 次の差制限は二つの値の差。 -/
theorem row_g_two (z : (P.row Λ A B).X₂.X 2) :
    (P.row Λ A B).g.f 2 z =
      diff P.support.f A B P.values Λ (prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 2 z) := by
  erw [row_g, desc_prodEquiv, fstRes_eq, sndRes_eq]
  funext l x
  rw [diff_apply]
  exact congrArg₂ (fun a b : Λ => a - b) (map_two_apply _ _ _ _ _ _ _ _ _ _ rfl)
    (map_two_apply _ _ _ _ _ _ _ _ _ _ rfl)

/-- 式(16.24a) の 2 次で、交差から第一領域への零延長が差制限の線形切断となる。 -/
theorem row_g_two_section (z : ((P.meet A B).complex Λ).X 2) :
    (P.row Λ A B).g.f 2
      ((prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 2).symm
        (zeroExtend P.support.f A B P.values Λ z)) = z := by
  rw [row_g_two, LinearEquiv.apply_symm_apply, diff_zeroExtend]

/-- 式(16.24a) の2次での短完全性。各ラベルの面上で評価する。 -/
theorem short_two :
    ((P.row Λ A B).map (eval _ _ 2)).ShortExact := by
  exact short_of_coordinates P.support.f A B P.values Λ
    (prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) 2)
    (f := (P.row Λ A B).f.f 2) (g := (P.row Λ A B).g.f 2)
    (HomologicalComplex.congr_hom (P.row Λ A B).zero 2)
    (P.row_f_two Λ A B) (P.row_g_two Λ A B)

end Area

end SHIGURE.Diagnostic.Gluing
