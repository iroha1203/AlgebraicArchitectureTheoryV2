import Formal.SHIGURE.Part5.Transport.IntertwiningFailure
import Formal.SHIGURE.Part5.Transport.IntertwiningMaximal
import Formal.SHIGURE.Part5.Transport.IntertwiningRestriction

/-!
# 構成14.10c　不許容の記録を含む比較関手の検査

## Implementation notes

同じ二乗の記録上で不許容部分の恒等比較と正規形への制限を検査する。
係数写像には整数から二元体への剰余を使う。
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

/-- 符号反転は一方向だけの原始保存も満たさない。 -/
theorem flip_not_forward : ¬ Forward (sameTerms quadraticSpec) doubled doubled flip :=
  fun h => flip_fails h.primitive

/-- 恒等比較における必須の固定名と順辺の条件。 -/
theorem doubled_forward :
    Forward (sameTerms quadraticSpec) doubled doubled (Label.identity problem ℤ doubled.index) :=
  doubled_id.1

/-- 許容されない記録にも両行列の比較関手が作用する。 -/
theorem doubled_functor :
    letI : Groupoid.{0} (Raw problem ℤ) := allGroupoid (coherent_single quadraticSpec ℤ)
    letI : Groupoid.{0} (Raw problem (ZMod 2)) := allGroupoid (coherent_single quadraticSpec (ZMod 2))
    (allFunctor (D := problem) (t := sameTerms quadraticSpec) (coherent_single quadraticSpec ℤ)
      (coherent_single quadraticSpec (ZMod 2)) reduce).map (𝟙 doubled) =
      𝟙 (rawMap problem reduce doubled) := by
  letI : Groupoid.{0} (Raw problem ℤ) := allGroupoid (coherent_single quadraticSpec ℤ)
  letI : Groupoid.{0} (Raw problem (ZMod 2)) := allGroupoid (coherent_single quadraticSpec (ZMod 2))
  exact (allFunctor (D := problem) (t := sameTerms quadraticSpec) (coherent_single quadraticSpec ℤ)
    (coherent_single quadraticSpec (ZMod 2)) reduce).map_id doubled

/-- 同じ不許容記録の恒等比較を、逆元の欄を含む関手で移す。 -/
theorem doubled_identity_mod_two :
    letI := rawGroupoid problem (sameTerms quadraticSpec) (coherent_single quadraticSpec ℤ)
    letI := rawGroupoid problem (sameTerms quadraticSpec) (coherent_single quadraticSpec (ZMod 2))
    (rawFunctor problem (sameTerms quadraticSpec) (coherent_single quadraticSpec ℤ)
      (coherent_single quadraticSpec (ZMod 2)) reduce).map (𝟙 doubled) =
      𝟙 (rawMap problem reduce doubled) := by
  letI := rawGroupoid problem (sameTerms quadraticSpec) (coherent_single quadraticSpec ℤ)
  letI := rawGroupoid problem (sameTerms quadraticSpec) (coherent_single quadraticSpec (ZMod 2))
  exact (rawFunctor problem (sameTerms quadraticSpec) (coherent_single quadraticSpec ℤ)
    (coherent_single quadraticSpec (ZMod 2)) reduce).map_id doubled

/-- 許容部分への制限は第8章の比較の係数変更と一致する。 -/
theorem restricted_reduction :
    letI : Groupoid.{0} ((rawData problem ℤ).Data (indexedDiagramRuleShape problem.spec).outputType) :=
      rawGroupoid problem (sameTerms quadraticSpec) (coherent_single quadraticSpec ℤ)
    letI : Groupoid.{0} ((rawData problem (ZMod 2)).Data (indexedDiagramRuleShape problem.spec).outputType) :=
      rawGroupoid problem (sameTerms quadraticSpec) (coherent_single quadraticSpec (ZMod 2))
    expand problem (sameTerms quadraticSpec) (coherent_single quadraticSpec ℤ) ⋙
        (rawReading problem (sameTerms quadraticSpec) (coherent_single quadraticSpec ℤ)
          (coherent_single quadraticSpec (ZMod 2)) reduce).admitted =
      send problem reduce ⋙ expand problem (sameTerms quadraticSpec)
        (coherent_single quadraticSpec (ZMod 2)) :=
  expand_change problem (sameTerms quadraticSpec) (coherent_single quadraticSpec ℤ)
    (coherent_single quadraticSpec (ZMod 2)) reduce


end Example
end Intertwining
end SHIGURE.Transport.Constraint
