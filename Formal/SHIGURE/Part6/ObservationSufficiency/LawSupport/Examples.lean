import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Coarsening
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.TrianglePeriod

/-!
# 定理20.13　例20.10 の三角形による両方向の検査

## Implementation notes

同じ表に二つの併合を適用する。二頂点だけの併合では任意の十分 Law 族を扱い、
三頂点をまとめた場合は指示関数一つの族に限っても同型性が破れる。
-/

namespace SHIGURE.LawSupport.Triangle

open CategoryTheory Diagnostic HomologicalComplex Coarsening.Triangle
universe t j

/-- 二頂点だけの併合から得る定理20.13 の原始比較は安全。 -/
theorem pair_safe : (cycle.primitive (merge 2)).Safe ℚ :=
  (cycle.safe_iff_primitive _).mp merge_two_safe

/-- 二頂点だけの併合は全十分 Law 族の一次比較を保つ。 -/
theorem pair_laws {L : Type} [Finite L] {W : L → Type t}
    (D : ReadingData.{0,t,j} cycle.S L W)
    (h : Sufficient D.value (cycle.primitive (merge 2)).coarse) :
    IsIso (homologyMap ((cycle.primitive (merge 2)).lawMap ℚ D h) 1) :=
  pair_safe.law D h

/-- 全併合から得る定理20.13 の原始比較は安全でない。 -/
theorem total_unsafe : ¬ (cycle.primitive ⊤).Safe ℚ :=
  fun h => top_not_safe ((cycle.safe_iff_primitive ⊤).mpr h)

/-- 全併合の一次比較は実際に指示関数の Law 族で同型性を失う。 -/
theorem total_indicator :
    ∃ A, ¬ IsIso (homologyMap ((cycle.primitive ⊤).lawMap ℚ
      (indicator.{0,0,t,j} (cycle.primitive ⊤).coarse A)
      (indicator_sufficient _ A)) 1) :=
  not_forall.mp (fun h => total_unsafe ((cycle.primitive ⊤).safe_of_indicators ℚ h))

end SHIGURE.LawSupport.Triangle
