import Formal.SHIGURE.Part5.Diagnostics.GlueProd

/-!
# 例20.15　局所コチェインの組の微分

## Implementation notes

式 (16.24a) の中項には複体の二項直和を用いる。各射影が微分と
可換であることから、持ち上げの微分を二つの局所座標で計算する。
-/

namespace SHIGURE.LawSupport

open CategoryTheory CategoryTheory.Limits HomologicalComplex Diagnostic.Gluing
universe u r
noncomputable section
variable {Λ : Type r} [CommRing Λ] (D E : CochainComplex (ModuleCat.{u} Λ) ℤ)

/-- 例20.15 の二項直和の微分は成分ごとの微分。 -/
theorem prod_d (x : (D ⊞ E).X 0) :
    prodEquiv D E 1 ((D ⊞ E).d 0 1 x) =
      (D.d 0 1 (prodEquiv D E 0 x).1, E.d 0 1 (prodEquiv D E 0 x).2) := by
  rw [prodEquiv_apply, prodEquiv_apply]
  exact Prod.ext
    (ConcreteCategory.congr_hom ((biprod.fst : D ⊞ E ⟶ D).comm 0 1).symm x)
    (ConcreteCategory.congr_hom ((biprod.snd : D ⊞ E ⟶ E).comm 0 1).symm x)

/-- 例20.15 で第二領域の持ち上げが零のときの微分。 -/
theorem prod_d_first (x : D.X 0) :
    prodEquiv D E 1 ((D ⊞ E).d 0 1 ((prodEquiv D E 0).symm (x, 0))) =
      (D.d 0 1 x, 0) := by
  rw [prod_d, LinearEquiv.apply_symm_apply]
  exact Prod.ext rfl (map_zero _)

end
end SHIGURE.LawSupport
