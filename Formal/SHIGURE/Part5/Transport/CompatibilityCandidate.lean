import Formal.SHIGURE.Part5.Transport.CompatibilityContext
import Formal.SHIGURE.Part5.Transport.CompatibilityDiagram
import Formal.SHIGURE.Part5.Transport.CompatibilityImage

/-!
# 構成14.10c　候補上の宣言制限の標準比較

## Implementation notes

実現側で証明した等式を全ての候補の行列比較に戻す。第8章で選ばれた比較そのものが、
成分抽出から得た第5部の可換式に一致することを示す。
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
open Restriction PolynomialIndexedNativeComparisons
namespace Compatibility
variable [Algebra k R] [Algebra k S] [Algebra k U]
variable {D : Input k} (C : Plan D)

/-- 候補上の二つの制限経路の標準比較は、すべての成分の一致を表す。 -/
theorem candidate (b : R →ₐ[k] S) :
    Restriction.compare C b = eqToIso (select_square C b) := by
  obtain ⟨p,a⟩ := realization D b
  obtain ⟨q,c⟩ := realize_context C R
  obtain ⟨r,d⟩ := realize_context C S
  obtain ⟨s,f⟩ := realization (smaller C) b
  obtain ⟨t,w⟩ := contextual C b
  have h := image (realize D R) (realize D S) (realize (smaller C) R) (realize (smaller C) S)
    (send D b) (Restriction.select C R) (Restriction.select C S) (send (smaller C) b)
    (move D b) (narrow C R) (narrow C S) (move (smaller C) b)
    _ _ _ _ _ (p := p.symm) (q := q.symm) (r := r.symm) (s := s.symm) (t := t)
    (congrArg Iso.symm a) (congrArg Iso.symm c) (congrArg Iso.symm d) (congrArg Iso.symm f) w
  let ff := indexedCandidateEvaluationFullyFaithful (R := S)
    (smaller C).spec D.shape (smaller C).same (smaller C).original
  exact reflect (realize (smaller C) S) ff _ (select_square C b) h


end Compatibility
end SHIGURE.Transport.Constraint
