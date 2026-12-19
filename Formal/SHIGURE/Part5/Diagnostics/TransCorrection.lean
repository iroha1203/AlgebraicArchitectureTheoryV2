import Formal.SHIGURE.Part5.Diagnostics.TransFormula

/-!
# 定理16.6　連結射が消える場合の補正

## Implementation notes

持ち上げの微分を順像係数の一次から打ち消し、元の適合空間の元への像を保つ細側のコサイクルを得る。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

variable {r : R m hm} {z : Dual ℚ (Ev m)} {w : Dual ℚ (Eh m)}

/-- 定理16.6 の連結射の消滅は λH に原始元があることと同値。 -/
theorem τ_zero_iff (hz : Represents m hm r z) (hw : Balances m z w) :
    τ m hm r = 0 ↔ ∃ u : Links m hm → ℚ, (middle m hm).d1 ℚ u = faceValue m w := by
  rw [τ_formula m hm hz hw, classOf_eq_zero_iff]
  rfl

/-- 定理16.6 の連結射が消えれば、順像係数による補正で細側の閉元を得る。 -/
theorem corrected (hz : Represents m hm r z) (hw : Balances m z w) (h : τ m hm r = 0) :
    ∃ u : Links m hm → ℚ, ∃ v : LinearMap.ker (K.d1 ℚ),
      v.val = edgeLift m z w - (show K.E → ℚ from (eps m hm).f 1 u) ∧
        toR m hm (classOf (K.cochains ℚ) 1 v) = r := by
  obtain ⟨u,hu⟩ := (τ_zero_iff m hm hz hw).mp h
  let v : LinearMap.ker (K.d1 ℚ) := ⟨edgeLift m z w - (show K.E → ℚ from (eps m hm).f 1 u),by
    have e := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp ((eps m hm).comm 1 2)) u
    change K.d1 ℚ ((eps m hm).f 1 u) = (eps m hm).f 2 ((middle m hm).d1 ℚ u) at e
    rw [LinearMap.mem_ker, map_sub, e, hu, eps_faceValue m hm hz hw, sub_self]⟩
  refine ⟨u,v,rfl,?_⟩
  have he : mapCocycle (ρ m hm) 1 v =
      (⟨ρ₁ m (edgeLift m z w),edgeLift_closed m hm hz hw⟩ : LinearMap.ker (l₂ m).dualMap) := by
    apply Subtype.ext
    rw [mapCocycle_val]
    change ρ₁ m (edgeLift m z w - (show K.E → ℚ from (eps m hm).f 1 u)) = ρ₁ m (edgeLift m z w)
    rw [map_sub, (one_preimage m hm _).mpr ⟨u,rfl⟩, sub_zero]
  rw [toR_apply]
  change relationEquiv m hm
    (HomologicalComplex.homologyMap (ρ m hm) 1 (classOf _ _ v)) = _
  rw [homologyMap_classOf, he]
  exact edgeLift_relation m hm hz hw

end SHIGURE.Diagnostic.Image
