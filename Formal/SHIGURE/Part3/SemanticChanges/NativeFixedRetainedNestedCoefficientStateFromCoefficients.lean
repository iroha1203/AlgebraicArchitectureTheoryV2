import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedCoefficient
import Formal.SHIGURE.Part3.SemanticChanges.NativeOrdinaryContextState

/-! # Coefficient change followed by context on ordinary retained fixed states -/
universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x


variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  {U V : ChosenContextFamily ident} (inside : U ≤ V)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i)) (B := A.presentation i)
      (names i) (names i) (U.val i)) (U.val l))
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i)) (B := A.presentation i)
      (names i) (names i) (V.val i)) (V.val l))
  {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : TensorStructure R K)

/-- The state along coefficients followed by restriction uses the opposite pasting. -/
theorem coefficientNestedContext_state
    {X Y : Total ident V names (@kept) (@treesV) R data} (H : X ⟶ Y) :
    type_of% (NativeFixedReduct.ordinaryContextState_paste
      (coefficientTransformation ident V names (@kept) (@treesV) b data)
      (nestedContextRows ident inside names (@kept) (@treesU) (@treesV) S ((fixedDataChange b).obj data)) H
      (coefficientChi ident V names (@kept) (@treesV) b data H.base)
      (nestedContextChi ident inside names (@kept) (@treesU) (@treesV) S ((fixedDataChange b).obj data) H.base)
      rfl (nestedContextChi_eq_row_cell ident inside names (@kept) (@treesU) (@treesV) S ((fixedDataChange b).obj data) H.base)) :=
  NativeFixedReduct.ordinaryContextState_paste
    (coefficientTransformation ident V names (@kept) (@treesV) b data)
    (nestedContextRows ident inside names (@kept) (@treesU) (@treesV) S ((fixedDataChange b).obj data)) H
    (coefficientChi ident V names (@kept) (@treesV) b data H.base)
    (nestedContextChi ident inside names (@kept) (@treesU) (@treesV) S ((fixedDataChange b).obj data) H.base)
    rfl (nestedContextChi_eq_row_cell ident inside names (@kept) (@treesU) (@treesV) S ((fixedDataChange b).obj data) H.base)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
