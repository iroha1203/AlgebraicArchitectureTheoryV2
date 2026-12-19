import Formal.SHIGURE.Part5.Transport.CompatibilityStrict
import Formal.SHIGURE.Part5.Transport.RestrictionComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedContextCoefficientComponent

/-!
# 構成14.10c　意味図式の宣言制限の比較

## Implementation notes

第8章で与えられた制限関手の成分を忘れずに、意味図式の宣言制限の正方形を読む。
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

/-- 第8章で指定された意味図式の係数・文脈比較は関手の厳密な等式に由来する。 -/
theorem contextual (b : R →ₐ[k] S) :
    ∃ h : move D b ⋙ narrow C S = narrow C R ⋙ move (smaller C) b,
      indexedSemanticContextCoefficientIso D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support b = eqToIso h := by
  apply of_app
  intro x
  exact ⟨indexedContextCoefficient_object D.spec
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) b x,
    indexedSemanticContextCoefficientIso_hom_app D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support b x⟩

/-- 許容された全記録上で、実現と文脈制限の比較も同じ標準比較である。 -/
theorem realize_context (R : Type u) [CommRing R] [Algebra k R] :
    ∃ h : Restriction.select C R ⋙ realize (smaller C) R = realize D R ⋙ narrow C R,
      indexedCandidateContextEvaluationIso (R := R) D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support = eqToIso h := by
  apply of_app
  intro x
  have e : ((Restriction.select C R ⋙ realize (smaller C) R).obj x) =
      (realize D R ⋙ narrow C R).obj x :=
    indexedSemanticCandidate_object (smaller C).spec ((realize D R ⋙ narrow C R).obj x)
  refine ⟨e,?_⟩
  change 𝟙 _ ≫ eqToHom e ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]


end Compatibility
end SHIGURE.Transport.Constraint
