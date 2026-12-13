import Formal.SHIGURE.Part3.SemanticChanges.RetainedSpecifiedStage
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedTotal

/-! # Original restriction on the supported tensor model category -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization

/-- Theorem 7.6. Restrict a native functor equality to the chosen full subcategories. -/
private theorem read_context {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    (P : ObjectProperty A) (Q : ObjectProperty B)
    (l : P.FullSubcategory ⥤ Q.FullSubcategory) (L : A ⥤ B)
    (p : A ⥤ C) (q : B ⥤ D) (f : C ⥤ D)
    (hl : l ⋙ Q.ι = P.ι ⋙ L) (hf : L ⋙ q = p ⋙ f) :
    l ⋙ (Q.ι ⋙ q) = (P.ι ⋙ p) ⋙ f := by
  rw [← Functor.assoc, hl, Functor.assoc, hf, Functor.assoc]

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) {U V : A.ContextFamily}
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (V.val i)).total (V.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)
  {S T : CommAlgCat.{u} k}

local notation "support[" W "," t "," d "]" =>
  originallyAdmitted A W names (@kept) t (@keptRelations) (@keptPartials) R raw d
local notation "forget[" W "," t "," Q "," d "]" =>
  FixedRetained.forgetTotal A W names (@kept) t (@keptRelations) (@keptPartials) Q d
local notation "supported[" W "," t "," Q "," d "]" =>
  ObjectProperty.ι (support[W, t, d]) ⋙ forget[W, t, Q, d]

variable (a : U ≤ V)

local notation "narrow[" d "]" =>
  originalSupportedNestedContext A a names (@kept) (@treesU) (@treesV) (@keptRelations)
    (@keptPartials) R raw d

/-- Theorem 7.6. Keep the original support when restricting at any later ring. -/
theorem originalSupportedNestedContext_forget (d : TensorDomainStructure.Diagrams S K) :
    narrow[d] ⋙ (supported[U, (@treesU), S, d]) =
      (supported[V, (@treesV), S, d]) ⋙ chosenModelRestriction A a S :=
  read_context (support[V, (@treesV), d]) (support[U, (@treesU), d]) (narrow[d])
    (FixedRetained.nestedContextRestriction A a names (@kept) (@treesU) (@treesV)
      (@keptRelations) (@keptPartials) S d)
    (forget[V, (@treesV), S, d]) (forget[U, (@treesU), S, d]) (chosenModelRestriction A a S) rfl
    (FixedRetained.nestedContextRestriction_forget A a names (@kept) (@treesU) (@treesV)
      (@keptRelations) (@keptPartials) S d)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
