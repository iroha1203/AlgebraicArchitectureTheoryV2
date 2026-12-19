import Formal.SHIGURE.Part5.Diagnostics.GlobalSquare
import Formal.SHIGURE.Part5.Diagnostics.GlueActualTest

/-!
# 定理16.25　実セルの列と局所比較の検査

## Implementation notes

定理16.24 の二点の例で連結射を余核へ降ろす。さらに定理16.25 の Z が局所比較の可逆性だけでは消えないことを、可換正方形の段階で確かめる。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
namespace Global
open LinearMap Defect


/-- 定理16.25 の実例で、異なる点の見える共通面を持つ列の Q から一次に送る。 -/
theorem pair_enter (x : ((pair.meet {false} {true}).complex ℚ).homology 0) :
    let r := (pair.toMeet ℚ {false} {true} 0).hom
    let δ := (pair.delta ℚ {false} {true} 0).hom
    enter r δ (pair.exact_sequence ℚ {false} {true} 0).2.1
      (Submodule.Quotient.mk x) = δ x :=
  enter_mk _ _ _ x

/-- 定理16.25 の一次の正方形。局所比較が恒等でも交差の比較が零なら像が失われる。 -/
theorem lost_one :
    let e := LinearMap.id (R := ℚ) (M := ℚ)
    Function.Bijective e ∧
      (1 : ℚ) ∈ lost e (0 : ℚ →ₗ[ℚ] ℚ) ∧ (1 : ℚ) ∉ lost e e :=
  ⟨Function.bijective_id,⟨⟨1,rfl⟩,rfl⟩,fun h => one_ne_zero h.2⟩

/-- 定理16.25 の同じ可換正方形では p が全射でない。 -/
theorem kerMap_failure :
    let e := LinearMap.id (R := ℚ) (M := ℚ)
    let z : ℚ →ₗ[ℚ] ℚ := 0
    ¬ Function.Surjective (kerMap e z e z (fun _ => rfl)) := by
  rintro e z h
  obtain ⟨x,hx⟩ := h ⟨1,rfl⟩
  have he : x.val = 1 := congrArg Subtype.val hx
  exact one_ne_zero (he.symm.trans x.property)

end Global

end SHIGURE.Diagnostic.Gluing
