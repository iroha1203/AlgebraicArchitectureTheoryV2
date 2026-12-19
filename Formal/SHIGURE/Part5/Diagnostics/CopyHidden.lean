import Formal.SHIGURE.Part5.Diagnostics.CopySelected
import Formal.SHIGURE.Part5.Diagnostics.CopyFull
import Formal.SHIGURE.Part5.Diagnostics.DeformSquare

/-!
# 例16.23　複製元が選ばれない場合と収縮の支持制限

## Implementation notes

全体の収縮を可視セルに制限した写像との一致を基底で確かめる。新しい名前が見えない場合は元の面と可視面が全単射になるため、二次鎖で既に同型となる。
-/

open CategoryTheory HomologicalComplex Finsupp
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Duplicate
open Deformation
variable {K : Cells.{u}} {X : Type u} [Finite X] {T : Type v}

variable {U : Support K T} (hu : U.FaceMono) (g : K.F) (A : Set T)
  (Λ : Type r) [CommRing Λ]

/-- 例16.23 の面複製の収縮は支持を保つ。 -/
theorem retract_supported (U : Support K T) :
    (retract K g Λ).Supported (support U g) U where
  v x y h := by
    have e : y = x := (single_apply_ne_zero.mp h).1
    subst y
    exact Set.Subset.rfl
  e x y h := by
    have e : y = x := (single_apply_ne_zero.mp h).1
    subst y
    exact Set.Subset.rfl
  f x y h := by
    rw [(retract_eq K g Λ).2.2] at h
    rw [(single_apply_ne_zero.mp h).1]
    exact Set.Subset.rfl

/-- 例16.23 の任意支持の比較は全体の収縮を同じ領域に制限したもの。 -/
theorem visibleCollapse_restrict :
    visibleCollapse hu g A Λ =
    (retract K g Λ).restrict (retract_supported g Λ U) (mono hu g) hu A := by
  refine Chain.ext_maps ?_ ?_ ?_
  · intro z
    apply embed_injective A Λ U.v
    erw [Chain.embed_restrict_v]
    rfl
  · intro z
    apply embed_injective A Λ U.e
    erw [Chain.embed_restrict_e]
    rfl
  · apply on_basis
    intro x
    apply embed_injective A Λ U.f
    erw [Chain.embed_restrict_f,embed_single,(retract_eq K g Λ).2.2,
      visibleCollapse_single,embed_single]
    rfl

variable (h : ¬ ∃ t, t ∈ U.f g ∧ t ∈ A)

/-- 例16.23 の複製元が見えない場合、二次鎖に新しい因子は現れない。 -/
def hiddenEquiv : (SeenFace hu g A →₀ Λ) ≃ₗ[Λ] ((U.visible hu A).F →₀ Λ) :=
  Finsupp.domLCongr (Equiv.ofBijective _ (project_bijective hu g A h))

/-- 例16.23 の非可視の場合の同型は可視な収縮そのものである。 -/
theorem hiddenEquiv_apply (z : SeenFace hu g A →₀ Λ) :
    hiddenEquiv hu g A Λ h z = (visibleCollapse hu g A Λ).f z := by
  refine on_basis (hiddenEquiv hu g A Λ h).toLinearMap (visibleCollapse hu g A Λ).f ?_ z
  intro x
  rw [visibleCollapse_single,hiddenEquiv,LinearEquiv.coe_coe,domLCongr_single]
  rfl

include h in
/-- 例16.23 の複製元が見えない場合、二次コホモロジーの比較も同型。 -/
theorem hidden_bijective :
    Function.Bijective (homologyMap (visibleCollapse hu g A Λ).pull 2).hom :=
  compare_bijective _ _ _ (project_bijective hu g A h)

end SHIGURE.Diagnostic.Duplicate
