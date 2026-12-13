import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedTotal
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorNestedContextTotalLaws

/-! # Unit and composition of actual nested specified-domain Tensor row restrictions

Construction 7.4 and Theorems 7.6–7.7 use the same supported inclusions on
models, comparisons and all finite nerves. Restriction retains the chosen
representatives, the given derivation supports, relation names and partial
names. The equalities on the total category follow from the pointwise
forgetful squares and the original diagram pullback laws.
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained

open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  (n : Subsignature K P.signature) {L M N : Context P} (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K)

/-- The identity inclusion restricts the original native models by the identity. -/
theorem originalContextModels_id (U : Context P) :
    Context.models (le_refl U) R = 𝟭 _ := by
  change Specified.pullback (Context.between (le_refl U)) R = 𝟭 _
  exact (pullback_of_arrow_eq _ (Interpretation.id U.selected) (Context.between_id U) R).trans
    (theory_identity U.selected R)

/-- Successive supported inclusions restrict actual native models by the direct inclusion. -/
theorem originalContextModels_comp (a : L ≤ M) (b : M ≤ N) :
    Context.models b R ⋙ Context.models a R = Context.models (a.trans b) R :=
  (theory_composition (Context.between a) (Context.between b) R).trans
    (pullback_of_arrow_eq ((Context.between b).comp (Context.between a))
      (Context.between (a.trans b)) (Context.between_comp a b) R)

/-- The actual retained restriction at the same context is the identity on all objects and maps. -/
theorem nestedContextAt_id (U : Context P) :
    nestedContextAt n (le_refl U) R D = 𝟭 _ := by
  apply fixed_native_functor_eq
    (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K) n U) R
    (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K) n U R D)
  rw [nestedContextAt_forget, originalContextModels_id, Functor.comp_id, Functor.id_comp]

/-- The actual nested restrictions compose with the direct original supporting inclusion. -/
theorem nestedContextAt_comp (a : L ≤ M) (b : M ≤ N) :
    nestedContextAt n b R D ⋙ nestedContextAt n a R D = nestedContextAt n (a.trans b) R D := by
  apply fixed_native_functor_eq
    (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K) n L) R
    (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K) n L R D)
  rw [Functor.assoc, nestedContextAt_forget, ← Functor.assoc, nestedContextAt_forget,
    Functor.assoc, originalContextModels_comp, nestedContextAt_forget]

end

section

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) {U V W : A.ContextFamily}
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (V.val i)).total (V.val l).total)
  (treesW : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (W.val i)).total (W.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K)

/-- Construction 7.4 specified unit. Apply identity restriction at each index of the supported
family to obtain the row law with fixed domains. -/
theorem nestedContextRows_id :
    nestedContextRows A (le_refl U) names (@kept) (@treesU) (@treesU) (@keptRelations) (@keptPartials) R D = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  apply Cat.ext
  exact nestedContextAt_id (names i.unop) R D (U.val i.unop)

/-- Row restrictions compose along the actual supporting context inclusions. -/
theorem nestedContextRows_comp (a : U ≤ V) (b : V ≤ W) :
    nestedContextRows A b names (@kept) (@treesV) (@treesW) (@keptRelations) (@keptPartials) R D ≫
      nestedContextRows A a names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R D =
    nestedContextRows A (a.trans b) names (@kept) (@treesU) (@treesW) (@keptRelations) (@keptPartials) R D := by
  apply NatTrans.ext
  funext i
  apply Cat.ext
  exact nestedContextAt_comp (names i.unop) R D (a i.unop) (b i.unop)

/-- Repeating the same supported context induces the whole identity functor. -/
theorem nestedContextRestriction_id :
    nestedContextRestriction A (le_refl U) names (@kept) (@treesU) (@treesU) (@keptRelations) (@keptPartials) R D =
      𝟭 _ := by
  unfold nestedContextRestriction
  rw [nestedContextRows_id, NativeFixedReduct.canonicalOrdinaryMap_id]

/-- The whole direct restriction agrees with the two original nested restrictions on every total H. -/
theorem nestedContextRestriction_comp (a : U ≤ V) (b : V ≤ W) :
    nestedContextRestriction A b names (@kept) (@treesV) (@treesW) (@keptRelations) (@keptPartials) R D ⋙
      nestedContextRestriction A a names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R D =
    nestedContextRestriction A (a.trans b) names (@kept) (@treesU) (@treesW) (@keptRelations) (@keptPartials) R D := by
  rw [nestedContextRestriction_eq, nestedContextRestriction_eq, nestedContextRestriction_eq,
    ← Pseudofunctor.CoGrothendieck.map_comp_eq, ← NativeFixedReduct.ordinary_change_comp,
    nestedContextRows_comp]

end
end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
