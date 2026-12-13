import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletionNested
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedCoefficient
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientAction

/-! # Original raw scalar extension commutes with actual nested context restriction -/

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

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "restrict" B:max d:max =>
  nestedContextRestriction A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) B d
local notation "includeTotal" W:max tree:max =>
  originalToCompletedTotal A W names (@kept) tree (@keptRelations) (@keptPartials) R raw
local notation "coefficient" W:max tree:max =>
  nativeTotalCoefficientChange A W names (@kept) tree (@keptRelations) (@keptPartials) R (complete R raw) b
local notation "rawCoefficient" W:max tree:max =>
  originalCoefficientChange A W names (@kept) tree (@keptRelations) (@keptPartials) b raw

/-- Paste the restriction squares for completion and coefficient change to obtain the original raw
transport identity of Setting 7.1. -/
private theorem pasteNestedCoefficient {A B C D E F : Type*}
    [Category A] [Category B] [Category C] [Category D] [Category E] [Category F]
    (f : A ⥤ B) (g : B ⥤ C) (g' : A ⥤ D) (f' : D ⥤ C)
    (a : C ⥤ E) (a' : D ⥤ F) (r : F ⥤ E)
    (source : f ⋙ g = g' ⋙ f') (target : f' ⋙ a = a' ⋙ r) :
    f ⋙ (g ⋙ a) = (g' ⋙ a') ⋙ r := by
  calc
    _ = (f ⋙ g) ⋙ a := (Functor.assoc f g a).symm
    _ = (g' ⋙ f') ⋙ a := congrArg (fun H => H ⋙ a) source
    _ = g' ⋙ (f' ⋙ a) := Functor.assoc g' f' a
    _ = g' ⋙ (a' ⋙ r) := congrArg (fun H => g' ⋙ H) target
    _ = _ := (Functor.assoc g' a' r).symm

/-- Both original paths of restriction and coefficients act equally on the
entire original fixed total, including arbitrary original theory and state arrows. -/
theorem originalCoefficient_nested :
    restrict R raw ⋙ rawCoefficient U (@treesU) =
      rawCoefficient V (@treesV) ⋙ restrict S (coefficientImage R b raw) := by
  have small : rawCoefficient U (@treesU) = includeTotal U (@treesU) ⋙ coefficient U (@treesU) := rfl
  have large : rawCoefficient V (@treesV) = includeTotal V (@treesV) ⋙ coefficient V (@treesV) := rfl
  rw [small, large]
  exact pasteNestedCoefficient
    (restrict R raw) (includeTotal U (@treesU)) (includeTotal V (@treesV)) (restrict R ((complete R raw).obj))
    (coefficient U (@treesU)) (coefficient V (@treesV)) (restrict S (coefficientImage R b raw))
    (originalCompletion_nestedTotal A inside names (@kept) (@treesU) (@treesV) (@keptRelations)
      (@keptPartials) R raw)
    (nestedContextCoefficientSquare A inside names (@kept) (@treesU) (@treesV) (@keptRelations)
      (@keptPartials) R (complete R raw) b)

end AllTheories
end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
