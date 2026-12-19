import Formal.SHIGURE.Part5.Transport.IntertwiningSign
import Formal.SHIGURE.Part5.Transport.IntertwiningWitness

/-!
# 構成14.10c　固定名と逆元欄の独立な検査

## Implementation notes

二乗の記録で、固定されたパラメータ sort の符号反転と単元条件の誤った逆元を
個別に検査する。後者だけが壊れても原始構造の比較は残る。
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
open PolynomialIndexedBasisReindex PolynomialIndexedMatrixComparisons
open PolynomialTotalTerminals PolynomialIndexedNativeComparisons
namespace Intertwining
open GeneralQuadraticExamples ActualModelExamples BoundedPrimitiveBasicExamples
open SHIGURE.Transport.Constraint.Test
namespace Example

/-- パラメータ sort のみを反転する行列。 -/
def reverseParameter : PolynomialBasisFamily ℤ (fun _ : SortName => 1)
  | .state => 1
  | .parameter => -1
  | .value => 1

/-- 固定宣言に反するラベル。 -/
def wrongPin : Label problem ℤ doubled.index doubled.index :=
  ⟨𝟙 _,fun _ => reverseParameter⟩

/-- 固定したベクトル 1 を −1 に送るため、固定宣言の比較にならない。 -/
theorem pins_fail : ¬ Pins wrongPin problem.original.fixed := by
  intro h
  have e := h ℤ () ⟨⟨⟨(),rfl⟩,false⟩,fun _ => 1⟩
  have eq : reverseParameter.natural.app ℤ .parameter (fun _ => 1) = (fun _ => 1) :=
    eq_of_heq (Sigma.mk.inj e).2
  have b := congrFun eq (0 : Fin 1)
  rw [PolynomialBasisFamily.natural_app (sig := signature)] at b
  simp [reverseParameter] at b

/-- 倍化した生記録で恒等ラベルは固定宣言と可換する。 -/
theorem pins_pass :
    Pins (Label.identity problem ℤ doubled.index) problem.original.fixed := doubled_id.1.fixed

/-- 状態の符号反転で失敗する原始比較はこの唯一の頂点のグラフである。 -/
theorem graph_fails :
    ¬ Graph (T := theory problem doubled.index ()) (W := theory problem doubled.index ())
      ((sameTerms quadraticSpec).term flip.arrow ()) (vertex doubled ()) (vertex doubled ())
      (act flip ()) := by
  intro h
  exact flip_fails (fun v => by cases v; exact h)

/-- 同じ頂点上の恒等行列は原始構造を保つ。 -/
theorem graph_passes :
    Graph (T := theory problem doubled.index ()) (W := theory problem doubled.index ())
      ((sameTerms quadraticSpec).term (𝟙 doubled.index) ()) (vertex doubled ()) (vertex doubled ())
      (act (Label.identity problem ℤ doubled.index) ()) :=
  doubled_id.1.primitive ()

/-- 逆元の記入だけを 0 に変える。 -/
def wrongInverse : Raw problem ℤ := { original with inverse := fun _ => 0 }

/-- 逆元の欄は原始構造、状態、固定同定とパラメータを変えない。 -/
theorem same_structure :
    Matches (sameTerms quadraticSpec) original wrongInverse
      (Label.identity problem ℤ original.index) := by
  have h := matches_id quadraticSpec original
  exact ⟨⟨h.1.primitive,h.1.square,h.1.source,h.1.target,h.1.fixed,h.1.parameter⟩,
    ⟨h.2.primitive,h.2.square,h.2.source,h.2.target,h.2.fixed,h.2.parameter⟩⟩

/-- 誤った逆元を許すと、同じ構造でも許容性が変わる。 -/
theorem wrong_inverse_fails :
    ¬ Corresponds (sameTerms quadraticSpec) original wrongInverse
      (Label.identity problem ℤ original.index) := by
  intro h
  have e := ((invariant h).mp valid_original).2.2.2.2.2.2.2 ()
  exact zero_ne_one ((zero_mul _).symm.trans e)

/-- 不許容の記録同士でも正しい恒等対応を保つ。 -/
theorem doubled_corresponds :
    Corresponds (sameTerms quadraticSpec) doubled doubled
      (Label.identity problem ℤ doubled.index) :=
  corresponds_id (coherent_single quadraticSpec ℤ) doubled


end Example
end Intertwining
end SHIGURE.Transport.Constraint
