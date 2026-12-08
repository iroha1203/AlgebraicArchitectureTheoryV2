import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedTotal
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletionRows

/-! # The embedding of original raw fixed rows commutes with supported context restriction -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization FixedRetained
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
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

local notation "restrictAt" d:max i:max => nestedContextAt (names i) (inside i) R d
local notation "includeAt" W:max i:max => originalToCompletedAt A W names R raw i

/-- Both ways to restrict and embed an actual original model and a fixed map
give the same native model and map in the smaller completed fiber. -/
theorem originalCompletion_nestedAt (i : J) :
    restrictAt raw i ⋙ includeAt U i = includeAt V i ⋙ restrictAt ((complete R raw).obj) i := by
  apply fixed_native_functor_eq
    (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
      (names i) (U.val i)) R
    (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      (names i) (U.val i) R (complete R raw).obj)
  let forgetU : FixedRetained.Models A U names R raw i ⥤ Specified.Models (U.val i).selected R :=
    Functor.Fiber.fiberInclusion
  let forgetV : FixedRetained.Models A V names R raw i ⥤ Specified.Models (V.val i).selected R :=
    Functor.Fiber.fiberInclusion
  have unitU := (originalToCompletedAt_forget A U names R raw i).trans (Functor.comp_id forgetU).symm
  have unitV := (originalToCompletedAt_forget A V names R raw i).trans (Functor.comp_id forgetV).symm
  have lower := nested_comp_forget (nestedContextAt_forget (names i) (inside i) R raw) unitU
  have upper := nested_comp_forget unitV (nestedContextAt_forget (names i) (inside i) R (complete R raw).obj)
  exact lower.trans upper.symm

local notation "restrictRows" d:max =>
  nestedContextRows A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R d
local notation "includeRows" W:max tree:max =>
  originalToCompletedRows A W names (@kept) tree (@keptRelations) (@keptPartials) R raw

/-- Preserve the exact theory pullbacks as well as each original context index. -/
theorem originalCompletion_nestedRows :
    restrictRows raw ≫ includeRows U (@treesU) =
      includeRows V (@treesV) ≫ restrictRows ((complete R raw).obj) := by
  apply NatTrans.ext
  funext i
  apply Cat.ext
  exact originalCompletion_nestedAt A inside names R raw i.unop

local notation "restrictTotal" d:max =>
  nestedContextRestriction A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R d
local notation "includeTotal" W:max tree:max =>
  originalToCompletedTotal A W names (@kept) tree (@keptRelations) (@keptPartials) R raw

/-- Both original total functors commute on every independent H, without
requiring coefficient change on the raw global diagram. -/
theorem originalCompletion_nestedTotal :
    restrictTotal raw ⋙ includeTotal U (@treesU) =
      includeTotal V (@treesV) ⋙ restrictTotal ((complete R raw).obj) :=
  NativeFixedReduct.ordinaryTotalSquare
    (originalCompletion_nestedRows A inside names (@kept) (@treesU) (@treesV)
      (@keptRelations) (@keptPartials) R raw)

end AllTheories
end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
