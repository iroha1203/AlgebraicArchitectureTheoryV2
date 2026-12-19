import Formal.SHIGURE.Part5.Transport.ConstraintTensorSelect
import Formal.SHIGURE.Part5.Transport.ConstraintTensorRaw

/-!
# 構成14.10c　正規形の宣言制限と係数変更

## Implementation notes

検査を外した後の関手の等式を利用し、比較の復元で同じ全行列が現れることも示す。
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

/-- 宣言制限と係数変更の正方形は任意の多項式記録の制限に対して可換。 -/
theorem select_square (b : R →ₐ[k] S) :
    send (input D) b ⋙ select C S = select C R ⋙ send (input (smaller C)) b := by
  apply inclusion_cancel (smaller C)
  rw [CategoryTheory.Functor.assoc, select_inclusion, ← CategoryTheory.Functor.assoc,
    inclusion_change, CategoryTheory.Functor.assoc, Restriction.select_square,
    CategoryTheory.Functor.assoc, inclusion_change,
    ← CategoryTheory.Functor.assoc (select C R), select_inclusion, CategoryTheory.Functor.assoc]

/-- 全比較行列の保持成分は生記録の宣言制限に一致する。 -/
theorem normalLabel_select {x y : Record (input D) R} (g : x ⟶ y) :
    normalLabel (input (smaller C)) ((select C R).map g) =
      Tensor.labelSelect C (normalLabel (input D) g) := by
  have e : forgetHom (smaller C) ((select C R).map g) =
      (Restriction.select C R).map (forgetHom D g) :=
    (homEquiv (smaller C) (selected C x) (selected C y)).apply_symm_apply
      ((inclusion D R ⋙ Restriction.select C R).map g)
  have a := forget_label (smaller C) ((select C R).map g)
  rw [e, Restriction.normalLabel_select, forget_label] at a
  exact (labels (smaller C)).injective a.symm


end Tensor
end SHIGURE.Transport.Constraint
