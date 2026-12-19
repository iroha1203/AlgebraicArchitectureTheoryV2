import Formal.SHIGURE.Part5.Diagnostics.QuotZero
import Formal.SHIGURE.Part5.Diagnostics.QuotOne
import Formal.SHIGURE.Part5.Diagnostics.QuotLink
import Formal.SHIGURE.Part5.Diagnostics.QuotTwo
import Formal.SHIGURE.Part5.Diagnostics.ImageInjective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# 定理16.6　双対短完全列

## Implementation notes

三次数で成分への降下を核と照合し、他次数は零対象の一意性で処理する。次数ごとの完全性から複体の圏での短完全性を得る。
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の一次の制限で消える元は Γ の成分上の関数による評価の像。 -/
theorem one_preimage (z : K.E → ℚ) :
    ρ₁ m z = 0 ↔ ∃ y : Links m hm → ℚ, (eps m hm).f 1 y = z :=
  (one_ker m hm z).trans (one_image m hm z)

/-- 定理16.6 の制限の核は全次数で構成16.5 の ε の像。 -/
theorem eps_ρ_exact (i : ℤ) : Function.Exact ((eps m hm).f i) ((ρ m hm).f i) := by
  by_cases h₀ : i = 0
  · subst i
    exact zero_preimage m hm
  by_cases h₁ : i = 1
  · subst i
    exact one_preimage m hm
  by_cases h₂ : i = 2
  · subst i
    exact two_preimage m hm
  have hz := (ModuleCat.subsingleton_of_isZero (Three.isZero_X (K.short ℚ) i h₀ h₁ h₂))
  intro z
  have he : z = 0 := @Subsingleton.elim _ hz _ _
  rw [he]
  exact iff_of_true (map_zero _) ⟨0,map_zero _⟩

/-- 定理16.6 の順像係数を評価してから退化部分に制限すると零。 -/
theorem eps_ρ : eps m hm ≫ ρ m hm = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  exact ModuleCat.hom_ext (LinearMap.ext fun x => (eps_ρ_exact m hm i).apply_apply_eq_zero x)

/-- 定理16.6 の複体 P、細コチェイン、Q の三項。 -/
def sequence : ShortComplex (CochainComplex (ModuleCat.{u} ℚ) ℤ) :=
  ShortComplex.mk (eps m hm) (ρ m hm) (eps_ρ m hm)

/-- 定理16.6 の短完全列の最初の射は構成16.5 の評価。 -/
theorem sequence_f : (sequence m hm).f = eps m hm := rfl

/-- 定理16.6 の短完全列の次の射は退化部分への制限。 -/
theorem sequence_g : (sequence m hm).g = ρ m hm := rfl

/-- 定理16.6 の体上の退化部分から得る双対短完全列。 -/
theorem shortExact : (sequence m hm).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact {
    mono_f := (ModuleCat.mono_iff_injective _).mpr (eps_injective m hm i)
    epi_g := (ModuleCat.epi_iff_surjective _).mpr (ρ_surjective m hm i)
    exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (eps_ρ_exact m hm i) }

end SHIGURE.Diagnostic.Image
