import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedRows
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedNativeCell
import Formal.SHIGURE.Part3.SemanticChanges.NativeOrdinaryTotalSquare

/-! # The whole actual specified restriction between supported retained contexts -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x

section AllTheories
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) {U V : A.ContextFamily}
  (inside : U ≤ V)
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
  (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R K)

/-- The actual whole total restriction, including every original theory arrow and native fixed map. -/
def nestedContextRestriction :
    Total A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R data ⥤
      Total A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R data :=
  NativeFixedReduct.canonicalOrdinaryMap
    (nestedContextRows A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data)

/-- The literal total is the original CoGrothendieck action of the actual fixed restriction row. -/
theorem nestedContextRestriction_eq :
    nestedContextRestriction A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data =
      Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange
        (nestedContextRows A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data)) := rfl

/-- Forgetting shared fixedness gives the same whole native restriction on the selected contexts. -/
theorem nestedContextRestriction_forget :
    nestedContextRestriction A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data ⋙
      forgetTotal A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R data =
    forgetTotal A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R data ⋙
      chosenModelRestriction A inside R := by
  have square := NativeFixedReduct.ordinaryTotalSquare
    (nestedContextRows_forget A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data)
  rw [nestedNativeContextRows_strong] at square
  exact square

/-- The native restriction readback retains every original comparison and inverse. -/
def nestedContextRestriction_forgetIso :
    nestedContextRestriction A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data ⋙
      forgetTotal A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R data ≅
    forgetTotal A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R data ⋙
      chosenModelRestriction A inside R :=
  eqToIso (nestedContextRestriction_forget A inside names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R data)

end AllTheories
end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
