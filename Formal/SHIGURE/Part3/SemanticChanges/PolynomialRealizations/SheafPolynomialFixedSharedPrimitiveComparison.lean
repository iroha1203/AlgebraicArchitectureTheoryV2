import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitiveChanges

/-! # Original indexed primitive presentations of all fixed change objects

## Implementation notes

Allow the two endpoints to vary independently in the same fixed category.
The object equivalence uses no choice of a theory comparison or derivation.
Theorem 7.6's comparison criterion can then be applied before any square
witness has been selected.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} {data : SharedModels X K}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K)

/-- Construction 7.5 and Theorem 7.6. Varying both ends and the original
index gives precisely the objects of the actual change groupoid. -/
def primitiveChangeEquiv (data : SharedModels X K) :
    (Σ A B : FixedTotal D U data, PrimitiveFixedChange D U A B) ≃
      ChangeGroupoid (FixedTotal D U data) where
  toFun H := change _ (assemble D U H.2.2)
  invFun C := ⟨C.of.left, C.of.right, recover D U C.of.hom⟩
  left_inv := by
    rintro ⟨A, B, H⟩
    exact congrArg (fun h => Sigma.mk A (Sigma.mk B h) :
      PrimitiveFixedChange D U A B → Σ A B : FixedTotal D U data, PrimitiveFixedChange D U A B)
      ((primitiveFixedHomEquiv D U A B).symm_apply_apply H)
  right_inv := by
    rintro ⟨⟨A, B, H⟩⟩
    exact congrArg (change _) ((primitiveFixedHomEquiv D U A B).apply_symm_apply H)

/-- Theorem 7.6. Apply the sortwise comparison test to two independent
primitive changes. The theory equation retains their original index arrows. -/
theorem primitiveComparison_iff {A B C E : FixedTotal D U data}
    (H : PrimitiveFixedChange D U A B) (L : PrimitiveFixedChange D U C E)
    (c : TotalComparisonData (chosenModels D U.ctx X).toPseudoFunctor' A.val B.val C.val E.val) :
    (∃! e : primitiveChangeEquiv D U data ⟨A, B, H⟩ ⟶ primitiveChangeEquiv D U data ⟨C, E, L⟩,
      e.iso.hom.left.val = c.source.toHom ∧ e.iso.hom.right.val = c.target.toHom) ↔
    (∃ q : H.1 ≫ c.target.theoryIso.hom = c.source.theoryIso.hom ≫ L.1,
      ∀ s, (c.rightState ⟨L.1, L.2.val.toHom⟩).onSort s ≫
        eqToHom (congrArg (fun f : A.val.base ⟶ E.val.base =>
          (((chosenModels D U.ctx X).map f.op).toFunctor.obj E.val.fiber).str.carrier s)
          q.symm) = (c.leftState ⟨H.1, H.2.val.toHom⟩).onSort s) ∧
    (∀ s : K.SortType, ∃ e, c.source.stateIso.hom.onSort
      ((U.names A.val.base).val.onSort s) = eqToHom e) ∧
    (∀ s : K.SortType, ∃ e, c.target.stateIso.hom.onSort
      ((U.names B.val.base).val.onSort s) = eqToHom e) :=
  comparison_iff_original_components D U (change _ (assemble D U H)) (change _ (assemble D U L)) c

end SHIGURE.PolynomialRealizations.FixedShared
