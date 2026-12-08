import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialSharedReduct
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedContextRows
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers

/-! # Whole polynomial changes with the same original shared reduct

## Implementation notes

Construction 7.5 uses one shared structure for all source and target theories.
Taking the Mathlib fiber of the total reduct enforces that object condition
and the corresponding identity on each Hom together. An object-only full
subcategory would still contain ambient arrows that change shared values.
-/

universe u j h

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}}

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Every chosen interpretation acts on the same original shared vocabulary. -/
def reductTransformation (U : NamedContext D K) (X : Scheme.{u}) :
    chosenModels D U.ctx X ⟶ (Functor.const Jᵒᵖ).obj (Cat.of (SharedModels X K)) where
  app i := (namedReduct (X := X) (T := (ContextFamilies.chosenTheory D U.ctx).obj i.unop)
    (U.names i.unop).val).toCatHom
  naturality {i l} f := by
    apply Cat.ext
    exact (namedPullbackSquare (X := X) ((ContextFamilies.chosenTheory D U.ctx).map f.unop)
      (U.names l.unop).val (U.names i.unop).val (U.fixed f.unop)).trans
      (Functor.comp_id _).symm

/-- The actual total reduct includes the original theory action and its equality cells. -/
def totalReduct (U : NamedContext D K) (X : Scheme.{u}) :=
  ordinaryTotalReduct (chosenModels D U.ctx X) (SharedModels X K) (reductTransformation D U X)

/-- All actual original models sharing one prescribed original sheaf structure. -/
abbrev FixedTotal (U : NamedContext D K) {X : Scheme.{u}} (data : SharedModels X K) :=
  (totalReduct D U X).Fiber data

/-- Identify the target reduct along the original theory arrow with the prescribed shared model. -/
private abbrev targetReductEquality (U : NamedContext D K) {data : SharedModels X K}
    {A B : FixedTotal D U data} (H : A.val ⟶ B.val) :
    ((reductTransformation D U X).app (op A.val.base)).toFunctor.obj
        (((chosenModels D U.ctx X).map H.base.op).toFunctor.obj B.val.fiber) = data :=
  (Functor.congr_obj (congrArg Cat.Hom.toFunctor
    ((reductTransformation D U X).naturality H.base.op)) B.val.fiber).trans B.property

/-- A whole original arrow is permitted exactly when its shared carrier maps
are the transported identities. The endpoints and original H vary independently. -/
theorem fixes_iff_original_components (U : NamedContext D K) {data : SharedModels X K}
    {A B : FixedTotal D U data} (H : A.val ⟶ B.val) :
    Fixes (totalReduct D U X) A B H ↔
      ∀ s : K.SortType, H.fiber.onSort ((U.names A.val.base).val.onSort s) =
        eqToHom (congrArg (fun M : SharedModels X K => M.str.carrier s)
          (A.property.trans (targetReductEquality D U (A := A) (B := B) H).symm)) := by
  unfold Fixes totalReduct
  rw [ordinary_total_reduct_map (chosenModels D U.ctx X) (SharedModels X K)
    (reductTransformation D U X) H]
  simp only [Category.assoc, eqToIso.hom, Cat.eqToHom_app, eqToHom_trans]
  exact namedReduct_fixes_iff (S := (ContextFamilies.chosenTheory D U.ctx).obj A.val.base)
    (U.names A.val.base).val A.property
    (targetReductEquality D U (A := A) (B := B) H) H.fiber

/-- All independent α, β and state comparisons satisfying their original
squares and both shared identities are the whole fixed change comparisons. -/
def fixedComparisonEquiv (U : NamedContext D K) {data : SharedModels X K}
    (A B : ChangeGroupoid (FixedTotal D U data)) :
    FixedTotalComparison (totalReduct D U X) data A.of B.of ≃ (A ⟶ B) :=
  fixedChangeHomEquiv (totalReduct D U X) data A B

end SHIGURE.PolynomialRealizations.FixedShared
