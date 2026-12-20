import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Mayer
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Connecting
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Bridge

/-!
# 例20.15　交差の (0,1) から得る大域比較の余核の生成元

## Implementation notes

式 (16.25a) の包含で送る元を、二度の商を経た交差の類として指定する。
この元が係数体の 1 に写り、その大域比較の余核での代表が実際に
周期 1 の類であることをともに確認する。
-/

namespace SHIGURE.LawSupport.Cycle

open CategoryTheory Diagnostic Diagnostic.Defect HomologicalComplex
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の大域比較と定理20.14 の全支持の比較の一次での可換性。 -/
theorem unionOne_compare (x : ((pointUnion k).complex Λ).homology 1) :
    unionOne k Λ (regionalOne k Λ (leftSet k ∪ rightSet k) x) =
      (system k true).one Λ Set.univ (homologyMap (pointUnionIso k Λ).hom 1 x) := by
  have h := congrArg (fun f => homologyMap f 1) (unionMap_eq k Λ)
  simp only [homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h x

/-- 例20.15 の交差の指定した類を q の余核に送ったもの。 -/
def cokerZ : Coker (q k Λ) := Submodule.Quotient.mk (Submodule.Quotient.mk (z k Λ))

/-- 例20.15 の交差の (0,1) は q の余核の係数 1 に対応。 -/
theorem cokerZ_one : cokerQEquiv k Λ (cokerZ k Λ) = 1 := by
  refine (fineQEquiv_mk k Λ (z k Λ)).trans ?_
  change (meetCoord k Λ (z k Λ)).2 - (meetCoord k Λ (z k Λ)).1 = _
  rw [z_coord]
  exact sub_zero _

/-- 例20.15 の余核の包含で (0,1) に対応する元は周期 1 の類で表される。 -/
theorem global_generator :
    globalEquiv k Λ (cokerZ k Λ) =
      Submodule.Quotient.mk ((unionOne k Λ).symm (edgeClass k Λ (pulse k Λ 1))) := by
  rw [← delta_pulse, LinearEquiv.symm_apply_apply]
  exact globalEquiv_mk k Λ (z k Λ)

/-- 例20.15 の大域比較の余核でこの生成元は非零。 -/
theorem global_ne : globalEquiv k Λ (cokerZ k Λ) ≠ 0 := by
  intro h
  have he := (globalEquiv k Λ).map_eq_zero_iff.mp h
  exact one_ne_zero ((cokerZ_one k Λ).symm.trans ((congrArg (cokerQEquiv k Λ) he).trans
    (map_zero _)))

/-- 例20.15 の大域比較の余核の任意の元は交差で指定した類の像のスカラー倍。 -/
theorem global_generated (x : globalCoker k Λ) :
    x = cokerQEquiv k Λ ((globalEquiv k Λ).symm x) • globalEquiv k Λ (cokerZ k Λ) := by
  obtain ⟨y, rfl⟩ := (globalEquiv k Λ).surjective x
  rw [LinearEquiv.symm_apply_apply, ← map_smul]
  apply congrArg (globalEquiv k Λ)
  apply (cokerQEquiv k Λ).injective
  rw [map_smul, cokerZ_one, smul_eq_mul, mul_one]

end
end SHIGURE.LawSupport.Cycle
