import Formal.SHIGURE.Part5.Transport.ConstraintTensorTest

/-!
# 構成14.10c　同じ階数の二入力と次数

## Implementation notes

入力量が二つのとき、次数の合計が同じ二つの単項式で入力位置別の判定を区別する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open PolynomialIndexedNativeComparisons
namespace Tensor

namespace Example

/-- 二つの入力位置にそれぞれ一つの座標を取る。 -/
def powerAt (i : Bool) : (Σ _ : Bool, Fin 1) →₀ ℕ :=
  Finsupp.single ⟨i,0⟩ 1

/-- 二つの入力から一回ずつ取った積は許される。 -/
theorem once_each : OnePerInput (powerAt false + powerAt true) := by
  intro i
  cases i <;> simp [powerAt, Finsupp.single_apply]

/-- 同じ総次数でも、一つ目を二回使うと二つ目の入力が欠ける。 -/
theorem twice_first : ¬ OnePerInput (powerAt false + powerAt false) := by
  intro h
  have e := h true
  simp [powerAt] at e

/-- 実例の一次の量の単項式は許される。 -/
theorem allowed_linear : Allowed (slot 1 (by decide)) :=
  (exponent 1 (by decide)).mpr rfl

/-- 同一の入力位置と座標の二乗は禁止される。 -/
theorem excluded_quadratic : ¬ Allowed (slot 2 le_rfl) :=
  mt (exponent 2 le_rfl).mp (by decide)

end Example


end Tensor
end SHIGURE.Transport.Constraint
