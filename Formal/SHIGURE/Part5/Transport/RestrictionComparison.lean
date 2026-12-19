import Formal.SHIGURE.Part5.Transport.RestrictionExtract
import Formal.SHIGURE.Part5.Transport.RestrictionCoefficientComparison

/-!
# 構成14.10c　制限した比較行列の復元と係数変更

## Implementation notes

全ての許容記録の比較に対し、意味図式を経由する第8章の制限と、直接行列を取り出す
制限を同定する。これにより係数変更との交換を関手の等式まで強める。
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
namespace Restriction
variable [Algebra k R] [Algebra k S] [Algebra k U]

open Intertwining PolynomialIndexedNativeComparisons
variable {D : Input k} (C : Plan D)

/-- 実行図式とその比較を制限する第8章の関手。 -/
def narrow (R : Type u) [CommRing R] [Algebra k R] : Native D R ⥤ Native (smaller C) R :=
  indexedSemanticContextFunctor (R := R) D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support

/-- 宣言を制限した正規形の比較は、同じ翻訳と保持された全ての比較行列を持つ。 -/
theorem normalLabel_select {x y : Record D R} (f : x ⟶ y) :
    normalLabel (smaller C) ((select C R).map f) = labelSelect C (normalLabel D f) := by
  let a := (narrow C R).map f.toNative
  refine act_ext (extract_index (smaller C) a) ?_
  intro v K _ _
  funext p
  apply pointForget_injective C y.1 v K
  rw [act_labelSelect, act_normal f]
  exact (congrArg (fun m : Point (smaller C) x.1 v K → Point (smaller C) y.1 v K =>
      pointForget C y.1 v K (m p))
    (extract_points (smaller C) a v K)).trans
      (indexedContextComparison_chart D.spec D.shape D.same D.original
        (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
        (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
        (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
        (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support f.toNative v K p)

/-- 全比較を含めて二つの経路は同じ関手。 -/
theorem select_square (b : R →ₐ[k] S) :
    send D b ⋙ select C S = select C R ⋙ send (smaller C) b := by
  refine Functor.hext (select_change C b) ?_
  intro x y f
  have h := normalLabel_select C ((comparisons D b).send f)
  rw [normalLabel_change, labelSelect_map, ← normalLabel_select, ← normalLabel_change] at h
  exact comparison_heq (smaller C) (select_change C b x) (select_change C b y) (heq_of_eq h)

end Restriction
end SHIGURE.Transport.Constraint
