import Formal.SHIGURE.Part5.Transport.ConstraintTensorSelectSquare
import Formal.SHIGURE.Part5.Transport.ConstraintTensorRawSquare
import Formal.SHIGURE.Part5.Transport.ReductSpecifiedNormal

/-!
# 構成14.10c　生比較の許容部分とテンソル記録の制限

## Implementation notes

指定された制限関手が生記録の全成分と全比較行列に作用するとき、許容部分への制限を第8章の正規形に照合する。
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
variable [Algebra k R] [Algebra k S] [Algebra k U]
open Restriction
variable {D : Input k} (C : Plan D)
open Intertwining

/-- テンソル記録を展開しても全成分の宣言制限が一致する。 -/
theorem normal_select (x : Record (input D) R) :
    ((normal (input (smaller C)) R).symm ((Tensor.select C R).obj x)).val =
      Tensor.rawSelect C ((normal (input D) R).symm x).val :=
  congrArg (wrap (smaller C)) (Restriction.normal_select C (Tensor.underlying D x))

/-- 各環内での全生比較の指定を許容部分に制限した関手は正規形の制限に一致する。 -/
theorem specified_normal {t : Terms (input D)} {u : Terms (input (smaller C))}
    (h : Coherent t R) (g : Coherent u R) :
    letI := rawGroupoid (input D) t h
    letI := rawGroupoid (input (smaller C)) u g
    ∀ (L : Raw (input D) R ⥤ Raw (input (smaller C)) R),
      (∀ x, L.obj x = Tensor.rawSelect C x) →
      (∀ {x y} (f : x ⟶ y), HEq (L.map f).val (Tensor.labelSelect C f.val)) →
      Tensor.select C R ⋙ Reduct.embed g = Reduct.embed h ⋙ L := by
  letI := rawGroupoid (input D) t h
  letI := rawGroupoid (input (smaller C)) u g
  intro L l p
  have obj (x : Record (input D) R) :
      (Reduct.embed g).obj ((Tensor.select C R).obj x) = L.obj ((Reduct.embed h).obj x) :=
    (Tensor.normal_select C x).trans (l _).symm
  refine Functor.hext obj ?_
  intro x y f
  apply Reduct.comparison_heq (P := Corresponds u) (obj x) (obj y)
  exact (heq_of_eq (Tensor.normalLabel_select C f)).trans (p ((Reduct.embed h).map f)).symm


end Tensor
end SHIGURE.Transport.Constraint
