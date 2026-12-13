import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedRows

/-! # Unit and composition of actual nested ordinary Tensor row restrictions -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained

open CategoryTheory Opposite TensorRealization

section Pointwise

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  (n : Subsignature K P.signature) {L M N : Context P} (R : CommAlgCat.{u} k) (D : TensorStructure R K)

/-- The identity inclusion restricts the original native models by the identity. -/
theorem originalContextModels_id (U : Context P) :
    Context.models (le_refl U) R = 𝟭 _ := by
  change modelPullback (Context.between (le_refl U)) R = 𝟭 _
  exact (modelPullback_of_arrow_eq _ (Interpretation.identity U.selected) (Context.between_id U) R).trans
    (modelPullback_identity U.selected R)

/-- Successive supported inclusions restrict actual native models by the direct inclusion. -/
theorem originalContextModels_comp (a : L ≤ M) (b : M ≤ N) :
    Context.models b R ⋙ Context.models a R = Context.models (a.trans b) R :=
  (modelPullback_comp (Context.between a) (Context.between b) R).trans
    (modelPullback_of_arrow_eq _ _ (Context.between_comp a b) R)

/-- The actual retained restriction at the same context is the identity on all objects and maps. -/
theorem nestedContextAt_id (U : Context P) :
    nestedContextAt n (le_refl U) R D = 𝟭 _ := by
  apply RetainedPointwise.fixed_native_functor_eq
    (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory n) n U) R
    (RetainedPointwise.retainedData (K := sharedPrimitiveTheory n) n U R D)
  rw [nestedContextAt_forget, originalContextModels_id, Functor.comp_id, Functor.id_comp]

/-- The actual nested restrictions compose with the direct original supporting inclusion. -/
theorem nestedContextAt_comp (a : L ≤ M) (b : M ≤ N) :
    nestedContextAt n b R D ⋙ nestedContextAt n a R D = nestedContextAt n (a.trans b) R D := by
  apply RetainedPointwise.fixed_native_functor_eq
    (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory n) n L) R
    (RetainedPointwise.retainedData (K := sharedPrimitiveTheory n) n L R D)
  rw [Functor.assoc, nestedContextAt_forget, ← Functor.assoc, nestedContextAt_forget,
    Functor.assoc, originalContextModels_comp, nestedContextAt_forget]

end Pointwise

section Rows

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

/-- Construction 7.4 tensor unit. For a reflexive context inclusion the pointwise fixed restriction
identities assemble into the identity transformation. -/
theorem nestedContextRows_id :
    nestedContextRows ident (le_refl U) names (@kept) (@treesU) (@treesU) R D = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  apply Cat.ext
  exact nestedContextAt_id (names i.unop) R D (U.val i.unop)

/-- Row restrictions compose along the actual supporting context inclusions. -/
theorem nestedContextRows_comp (a : U ≤ V) (b : V ≤ W) :
    nestedContextRows ident b names (@kept) (@treesV) (@treesW) R D ≫
      nestedContextRows ident a names (@kept) (@treesU) (@treesV) R D =
    nestedContextRows ident (a.trans b) names (@kept) (@treesU) (@treesW) R D := by
  apply NatTrans.ext
  funext i
  apply Cat.ext
  exact nestedContextAt_comp (names i.unop) R D (a i.unop) (b i.unop)

end Rows
end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
