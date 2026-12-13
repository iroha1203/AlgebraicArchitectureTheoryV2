import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientNested
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientSupport
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportPullback

/-! # Nested restriction preserves the original support through coefficient images -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization FixedRetained
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x

/-- Given compatible inclusions of the supported subcategories, lift the ambient restriction square
to a mixed comparison for Setting 7.1. -/
private def lift_context_square {C B D E : Type*}
    [Category C] [Category B] [Category D] [Category E]
    (P : ObjectProperty D) (Q : ObjectProperty E)
    (left : C ⥤ B) (right : D ⥤ E) (low : B ⥤ Q.FullSubcategory) (high : C ⥤ P.FullSubcategory)
    (narrow : P.FullSubcategory ⥤ Q.FullSubcategory)
    {B_low : B ⥤ E} {B_high : C ⥤ D}
    (read_low : low ⋙ Q.ι = B_low) (read_high : high ⋙ P.ι = B_high)
    (read_narrow : narrow ⋙ Q.ι = P.ι ⋙ right)
    (square : left ⋙ B_low = B_high ⋙ right) :
    left ⋙ low ≅ high ⋙ narrow := by
  have lifted : (left ⋙ low) ⋙ Q.ι = (high ⋙ narrow) ⋙ Q.ι := calc
    _ = left ⋙ (low ⋙ Q.ι) := Functor.assoc left low Q.ι
    _ = left ⋙ B_low := congrArg (fun F => left ⋙ F) read_low
    _ = B_high ⋙ right := square
    _ = (high ⋙ P.ι) ⋙ right := (congrArg (fun F => F ⋙ right) read_high).symm
    _ = high ⋙ (P.ι ⋙ right) := Functor.assoc high P.ι right
    _ = high ⋙ (narrow ⋙ Q.ι) := (congrArg (fun F => high ⋙ F) read_narrow).symm
    _ = _ := (Functor.assoc high narrow Q.ι).symm
  exact (Q.fullyFaithfulι.whiskeringRight C).preimageIso (eqToIso lifted)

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

variable {S : CommAlgCat.{u} k} (data : TensorDomainStructure.Diagrams S K)

local notation "support" W:max tree:max d:max =>
  originallyAdmitted A W names (@kept) tree (@keptRelations) (@keptPartials) R raw d
local notation "restrict" B:max d:max =>
  nestedContextRestriction A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) B d
local notation "supported" W:max tree:max b:max =>
  originalSupportedCoefficientChange A W names (@kept) tree (@keptRelations) (@keptPartials) R raw b

/-- Nested restriction at any coefficient ring still uses the support
computed from the original retained datum. -/
def originalSupportedNestedContext :
    (support V (@treesV) data).FullSubcategory ⥤ (support U (@treesU) data).FullSubcategory :=
  (support U (@treesU) data).lift ((support V (@treesV) data).ι ⋙ restrict S data) (fun X =>
    retained_admission_nested (names X.obj.base) (inside X.obj.base) R raw X.property)

/-- The entire nested context square lifts through the fully faithful support
inclusion, so it compares the actual supported image, with every map retained. -/
def originalSupportedNestedCoefficient (b : R ⟶ S) :
    restrict R raw ⋙ supported U (@treesU) b ≅
      supported V (@treesV) b ⋙
        originalSupportedNestedContext A inside names (@kept) (@treesU) (@treesV)
          (@keptRelations) (@keptPartials) R raw (coefficientImage R b raw) := by
  let target := coefficientImage R b raw
  let P := support V (@treesV) target
  let Q := support U (@treesU) target
  let left := restrict R raw
  let right := restrict S target
  let low := supported U (@treesU) b
  let high := supported V (@treesV) b
  let narrow := originalSupportedNestedContext A inside names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw target
  let B_low := originalCoefficientChange A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) b raw
  let B_high := originalCoefficientChange A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) b raw
  have read_low : low ⋙ Q.ι = B_low := rfl
  have read_high : high ⋙ P.ι = B_high := rfl
  have read_narrow : narrow ⋙ Q.ι = P.ι ⋙ right := rfl
  have square : left ⋙ B_low = B_high ⋙ right :=
    originalCoefficient_nested A inside names (@kept) (@treesU) (@treesV) (@keptRelations)
      (@keptPartials) R raw b
  exact lift_context_square P Q left right low high narrow read_low read_high read_narrow square

end AllTheories
end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
