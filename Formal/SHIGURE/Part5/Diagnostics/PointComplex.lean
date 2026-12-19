import Formal.SHIGURE.Part5.Diagnostics.TransCompare
import Formal.SHIGURE.Part5.Diagnostics.ImagePointFiber

/-!
# 例16.7　一点と順像係数の複体

## Implementation notes

粗辺と粗面がないので、どの持ち上げ成分も一次と二次には現れない。零次の値は三角形の連結成分で評価する。
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module
noncomputable section
namespace SHIGURE.Diagnostic.Image
namespace Point

/-- 例16.7 の P の零次には連結な三角形の一成分がある。 -/
def constants : (Verts collapse compatible → ℚ) ≃ₗ[ℚ] ℚ where
  toFun x := x ⟨(),center⟩
  invFun q := fun _ => q
  left_inv x := by
    funext v
    obtain ⟨⟨⟩,u⟩ := v
    exact congrArg (fun w => x ⟨(),w⟩) (fiber_connected u).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 例16.7 の定数表示は唯一の粗頂点の中心成分で評価する。 -/
theorem constants_apply (x : Verts collapse compatible → ℚ) :
    constants x = x ⟨(),center⟩ := rfl

/-- 例16.7 の粗側の一次は零。 -/
theorem coarse_one : IsZero ((cells.cochains ℚ).X 1) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => funext fun e => e.elim⟩

/-- 例16.7 の P の一次は零。 -/
theorem direct_one : IsZero ((direct collapse compatible).X 1) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => funext fun e => e.1.elim⟩

/-- 例16.7 の P の二次は零。 -/
theorem direct_two : IsZero ((direct collapse compatible).X 2) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => funext fun t => t.1.elim⟩

/-- 例16.7 の粗側の一次コホモロジーは零。 -/
theorem coarse_H : IsZero ((cells.cochains ℚ).homology 1) :=
  by
    apply HomologicalComplex.ExactAt.isZero_homology
    apply ShortComplex.exact_of_isZero_X₂
    exact coarse_one

/-- 例16.7 の P の一次コホモロジーは零。 -/
theorem direct_H₁ : IsZero ((direct collapse compatible).homology 1) :=
  by
    apply HomologicalComplex.ExactAt.isZero_homology
    apply ShortComplex.exact_of_isZero_X₂
    exact direct_one

/-- 例16.7 の P の二次コホモロジーは零。 -/
theorem direct_H₂ : IsZero ((direct collapse compatible).homology 2) :=
  by
    apply HomologicalComplex.ExactAt.isZero_homology
    apply ShortComplex.exact_of_isZero_X₂
    exact direct_two

end Point

end SHIGURE.Diagnostic.Image
