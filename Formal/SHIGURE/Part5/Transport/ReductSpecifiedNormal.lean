import Formal.SHIGURE.Part5.Transport.ReductNormal
import Formal.SHIGURE.Part5.Transport.ReductSpecified

/-!
# 構成14.10c　指定された制限の許容部分

## Implementation notes

定義8.1の各環で指定された関手に対し、指定の行列と対象の計算だけを用いる。
逆元の正しい全ての構造比較での不変性は課さない。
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
open Restriction Intertwining PolynomialIndexedNativeComparisons
namespace Reduct
variable [Algebra k R] [Algebra k S] [Algebra k U]
variable {D : Input k} (C : Plan D)

/-- 元の比較の指定に沿った制限は、正規形を展開した許容部分での制限に一致する。 -/
theorem specified_normal {t : Terms D} {u : Terms (smaller C)}
    (h : Coherent t R) (g : Coherent u R) :
    letI := rawGroupoid D t h
    letI := rawGroupoid (smaller C) u g
    ∀ (L : Raw D R ⥤ Raw (smaller C) R),
      (∀ x, L.obj x = rawSelect C x) →
      (∀ {x y} (f : x ⟶ y), HEq (L.map f).val (labelSelect C f.val)) →
      Restriction.select C R ⋙ embed g = embed h ⋙ L := by
  letI := rawGroupoid D t h
  letI := rawGroupoid (smaller C) u g
  intro L l p
  have obj (x : Record D R) :
      (embed g).obj ((Restriction.select C R).obj x) = L.obj ((embed h).obj x) :=
    (normal_select C x).trans (l _).symm
  refine Functor.hext obj ?_
  intro x y f
  apply comparison_heq (P := Corresponds u) (obj x) (obj y)
  exact (heq_of_eq (normalLabel_select C f)).trans (p ((embed h).map f)).symm


end Reduct
end SHIGURE.Transport.Constraint
