import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorNestedContextRowLaws
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedTotal

/-! # Unit and composition of whole supported ordinary Tensor context restrictions -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory Opposite

/-- The actual ordinary total construction carries the original row identity to the whole identity. -/
theorem canonicalOrdinaryMap_id {J : Type j} [Category.{h} J] (F : Jᵒᵖ ⥤ Cat) :
    canonicalOrdinaryMap (𝟙 F) = 𝟭 (TotalCategory F.toPseudoFunctor') := by
  refine Functor.hext (fun _ => rfl) ?_
  intro X Y H
  apply heq_of_eq
  refine Pseudofunctor.CoGrothendieck.Hom.ext ((canonicalOrdinaryMap (𝟙 F)).map H) H (by rfl) ?_
  exact ordinaryTotalMap_fiber (𝟙 F) H

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained

open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  {U V W : ChosenContextFamily ident} (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (V.val i)) (V.val l))
  (treesW : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (W.val i)) (W.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K)

/-- Repeating the same supported context induces the whole identity functor. -/
theorem nestedContextRestriction_id :
    nestedContextRestriction ident (le_refl U) names (@kept) (@treesU) (@treesU) R D = 𝟭 _ := by
  unfold nestedContextRestriction
  rw [nestedContextRows_id, NativeFixedReduct.canonicalOrdinaryMap_id]

/-- The whole direct restriction agrees with the two original nested restrictions on every total H. -/
theorem nestedContextRestriction_comp (a : U ≤ V) (b : V ≤ W) :
    nestedContextRestriction ident b names (@kept) (@treesV) (@treesW) R D ⋙
      nestedContextRestriction ident a names (@kept) (@treesU) (@treesV) R D =
    nestedContextRestriction ident (a.trans b) names (@kept) (@treesU) (@treesW) R D := by
  rw [nestedContextRestriction_eq, nestedContextRestriction_eq, nestedContextRestriction_eq,
    ← Pseudofunctor.CoGrothendieck.map_comp_eq, ← NativeFixedReduct.ordinary_change_comp,
    nestedContextRows_comp]

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
