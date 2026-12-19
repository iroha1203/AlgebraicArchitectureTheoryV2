import Formal.SHIGURE.Part5.Transport.ConstraintTensorCancel
import Formal.SHIGURE.Part5.Transport.ConstraintTensorCut
import Formal.SHIGURE.Part5.Transport.RestrictionComparison

/-!
# 構成14.10c　テンソル記録の全比較を伴う宣言制限

## Implementation notes

多項式記録の許容する制限を、全行列の復元と禁止座標の消滅によってテンソル記録上へ持ち上げる。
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

/-- 宣言を小さくしても、残った全ての操作と量が多重線形である。 -/
def selected (x : Record (input D) R) : Record (input (smaller C)) R :=
  lift (smaller C) ((Restriction.select C R).obj (underlying D x))
    (select_tensor C (x := underlying D x) (underlying_tensor D x))

/-- 許容されたテンソル記録と比較の宣言制限。 -/
def select (R : Type u) [CommRing R] [Algebra k R] :
    Record (input D) R ⥤ Record (input (smaller C)) R where
  obj := selected C
  map {x y} f := (homEquiv (smaller C) (selected C x) (selected C y)).symm
    ((inclusion D R ⋙ Restriction.select C R).map f)
  map_id x := by
    rw [CategoryTheory.Functor.map_id]
    exact (fullyFaithful (smaller C) R).preimage_id (X := selected C x)
  map_comp {x y z} f g := by
    rw [CategoryTheory.Functor.map_comp]
    exact (fullyFaithful (smaller C) R).preimage_comp
      (X := selected C x) (Y := selected C y) (Z := selected C z) _ _

/-- 全ての比較の像が元の宣言制限の像と一致する。 -/
theorem select_inclusion :
    select C R ⋙ inclusion (smaller C) R = inclusion D R ⋙ Restriction.select C R := by
  refine Functor.hext (fun _ => rfl) ?_
  intro x y f
  exact heq_of_eq ((homEquiv (smaller C) (selected C x) (selected C y)).apply_symm_apply
    ((inclusion D R ⋙ Restriction.select C R).map f))


end Tensor
end SHIGURE.Transport.Constraint
