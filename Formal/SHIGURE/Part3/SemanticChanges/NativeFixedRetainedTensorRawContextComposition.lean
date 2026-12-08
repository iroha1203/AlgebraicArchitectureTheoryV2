import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorNestedContextTotalLaws
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContext

/-! # Identity and composition of the actual unrefixed retained raw restrictions -/

universe u j h x

noncomputable section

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
  (R : CommAlgCat.{u} k) (D : TensorStructure R K) (n : ℕ)

local notation "evaluate[" C "," tree "]" =>
  Equivalence.functor (retainedRawPathsEquivalence ident names (@kept) C tree R D n)
local notation "restrict[" h "," left "," right "]" =>
  retainedRawContextPaths ident names (@kept) h left right R D n
local notation "evaluation[" h "," left "," right "]" =>
  retainedRawContextPaths_evaluation ident names (@kept) h left right R D n
local notation "native[" h "," left "," right "]" =>
  nestedContextRestriction ident h names (@kept) left right R D

/-- The identity restriction of original retained paths reads the whole native identity. -/
def retainedRawContextIdentity :
    restrict[le_refl U, (@treesU), (@treesU)] ≅ 𝟭 _ :=
  EvaluatedTransport.lift (Functor.FullyFaithful.ofFullyFaithful (evaluate[U, (@treesU)]))
    (evaluation[le_refl U, (@treesU), (@treesU)]) (EvaluatedTransport.unit (evaluate[U, (@treesU)]))
    (changeNerveMapIso (eqToIso (nestedContextRestriction_id ident names (@kept) (@treesU) R D)) n ≪≫
      changeNerveMapId _ n)

/-- Two actual restrictions compare to the direct supported restriction on the whole raw path. -/
def retainedRawContextComposition (a : U ≤ V) (b : V ≤ W) :
    restrict[b, (@treesV), (@treesW)] ⋙ restrict[a, (@treesU), (@treesV)] ≅
      restrict[a.trans b, (@treesU), (@treesW)] :=
  EvaluatedTransport.lift (Functor.FullyFaithful.ofFullyFaithful (evaluate[U, (@treesU)]))
    (EvaluatedTransport.paste (evaluation[b, (@treesV), (@treesW)]) (evaluation[a, (@treesU), (@treesV)]))
    (evaluation[a.trans b, (@treesU), (@treesW)])
    ((changeNerveMapComp (native[b, (@treesV), (@treesW)]) (native[a, (@treesU), (@treesV)]) n).symm ≪≫
      changeNerveMapIso (eqToIso
        (nestedContextRestriction_comp ident names (@kept) (@treesU) (@treesV) (@treesW) R D a b)) n)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
