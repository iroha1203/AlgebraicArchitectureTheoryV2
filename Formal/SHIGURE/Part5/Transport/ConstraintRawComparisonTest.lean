import Formal.SHIGURE.Part5.Transport.ConstraintPinned
import Formal.SHIGURE.Part5.Transport.ConstraintRawRestriction
import Formal.SHIGURE.Part5.Transport.ConstraintRawTest

/-!
# 構成14.10c　倍化した状態での生記録と比較の検査

## Implementation notes

同じ状態を倍にした記録について、固定基底の恒等比較と、その記録から許容記録への
比較の不在を確認する。比較条件を取り除くと許容性の不変性が失われる。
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

open GeneralQuadraticExamples MvPolynomial
namespace Test

/-- 固定基底の比較は状態を倍にした記録にも存在する。 -/
theorem doubled_identity :
    matchesAll problem (pinned quadraticSpec) doubled doubled
      (Label.identity problem ℤ doubled.index) :=
  (pinned_closed quadraticSpec ℤ).identity doubled

/-- 同じ基底で恒等の状態と倍化した状態を比較することはできない。 -/
theorem doubled_mismatch (f : Label problem ℤ original.index doubled.index) :
    ¬ matchesAll problem (pinned quadraticSpec) original doubled f :=
  fun h => invalid_doubled ((pinned_invariant quadraticSpec ℤ h).mp valid_original)

/-- 可換式を全て省くと、恒等行列だけでも許容性を保てない。 -/
theorem unrestricted_not_invariant : ¬ Invariant problem (fun _ => ∅) ℤ := by
  intro h
  have e : matchesAll problem (fun _ => ∅) original doubled
      (Label.identity problem ℤ original.index) := fun _ hp => False.elim hp
  exact invalid_doubled ((h e).mp valid_original)

/-- 定数1を零とする方程式は恒等比較を排除するので、比較亜群を与えない。 -/
theorem impossible_not_closed : ¬ Closed problem (fun _ => {1}) ℤ := by
  intro h
  have e := h.identity doubled 1 rfl
  rw [map_one] at e
  exact one_ne_zero e

/-- 倍化した不許容の状態上でも係数変更は恒等比較を保つ。 -/
theorem doubled_identity_mod_two :
    letI := rawGroupoid problem (pinned quadraticSpec) (pinned_closed quadraticSpec ℤ)
    letI := rawGroupoid problem (pinned quadraticSpec) (pinned_closed quadraticSpec (ZMod 2))
    (rawFunctor problem (pinned quadraticSpec) (pinned_closed quadraticSpec ℤ)
      (pinned_closed quadraticSpec (ZMod 2)) reduce).map (𝟙 doubled) =
      𝟙 (rawMap problem reduce doubled) := by
  letI := rawGroupoid problem (pinned quadraticSpec) (pinned_closed quadraticSpec ℤ)
  letI := rawGroupoid problem (pinned quadraticSpec) (pinned_closed quadraticSpec (ZMod 2))
  exact (rawFunctor problem (pinned quadraticSpec) (pinned_closed quadraticSpec ℤ)
    (pinned_closed quadraticSpec (ZMod 2)) reduce).map_id doubled

end Test


namespace Test

/-- 係数環を変えた全てのテストを含めても、倍化した記録の恒等比較が存在する。 -/
theorem doubled_tested :
    tested problem (pinned quadraticSpec) doubled doubled
      (Label.identity problem ℤ doubled.index) :=
  tested_identity problem _ (pinned_closed quadraticSpec ℤ) doubled

/-- 許容性が異なる両端は全テストを通らない。 -/
theorem doubled_not_tested (f : Label problem ℤ original.index doubled.index) :
    ¬ tested problem (pinned quadraticSpec) original doubled f :=
  fun h => invalid_doubled ((tested_invariant _ _ h).mp valid_original)

/-- 倍化記録を含む生記録の輸送を許容部分に制限し、第8章の輸送と照合する。 -/
theorem restricted_reduction :
    letI : Groupoid.{0} ((rawData problem ℤ).Data (indexedDiagramRuleShape problem.spec).outputType) :=
      rawGroupoid problem (pinned quadraticSpec) (pinned_closed quadraticSpec ℤ)
    letI : Groupoid.{0} ((rawData problem (ZMod 2)).Data (indexedDiagramRuleShape problem.spec).outputType) :=
      rawGroupoid problem (pinned quadraticSpec) (pinned_closed quadraticSpec (ZMod 2))
    expand problem (pinned quadraticSpec) (pinned_closed quadraticSpec ℤ) ⋙
        (rawReading problem (pinned quadraticSpec) (pinned_closed quadraticSpec ℤ)
          (pinned_closed quadraticSpec (ZMod 2)) reduce).admitted =
      send problem reduce ⋙ expand problem (pinned quadraticSpec)
        (pinned_closed quadraticSpec (ZMod 2)) :=
  expand_change problem (pinned quadraticSpec) (pinned_closed quadraticSpec ℤ)
    (pinned_closed quadraticSpec (ZMod 2)) reduce

end Test

end SHIGURE.Transport.Constraint
