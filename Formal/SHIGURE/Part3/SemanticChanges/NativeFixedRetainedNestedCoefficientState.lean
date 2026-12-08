import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedCoefficientStateFromCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedCoefficientStateTransport

/-! # The two original comparison cells on ordinary retained fixed states -/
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

/-- The ordinary Tensor instance of the mixed coefficient/context law in
Setting 7.1 and Theorem 7.6, on the original fixed state map. The containment
and derivation witnesses are the supported restriction of Construction 7.5.
Both formulas use the named cells of the original rows. -/
theorem nestedContextCoefficient_chi_paste
    {X Y : Total ident V names (@kept) (@treesV) R data} (H : X ⟶ Y) :
    type_of% (NativeFixedReduct.ordinaryContextState_pasting_right
      (nestedContextCoefficient_chi_paste_left ident inside names (@kept) (@treesU) (@treesV) b data H)
      (coefficientNestedContext_state ident inside names (@kept) (@treesU) (@treesV) b data H)) :=
  NativeFixedReduct.ordinaryContextState_pasting_right
    (nestedContextCoefficient_chi_paste_left ident inside names (@kept) (@treesU) (@treesV) b data H)
    (coefficientNestedContext_state ident inside names (@kept) (@treesU) (@treesV) b data H)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
