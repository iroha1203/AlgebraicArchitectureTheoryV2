import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedTotal
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientTotals

/-! # Coefficient change commutes with supported retained context restriction -/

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
  (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
  {S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- The original native coefficient square reflects to the two actual retained fixed fibers. -/
theorem nestedContextAt_coefficient_square (i : J) :
    nestedContextAt (names i) (inside i) R data.obj ⋙
      nativeCoefficientAt A U names R data b i =
    nativeCoefficientAt A V names R data b i ⋙
      nestedContextAt (names i) (inside i) S ((admissibleDataChange b).obj data).obj := by
  apply fixed_native_functor_eq
    (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
      (names i) (U.val i)) S
    (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      (names i) (U.val i) S ((admissibleDataChange b).obj data).obj)
  let inclusion : Models A V names R data.obj i ⥤ Specified.Models (V.val i).selected R :=
    Functor.Fiber.fiberInclusion
  have left := nested_comp_forget (nestedContextAt_forget (names i) (inside i) R data.obj)
    (nativeCoefficientAt_forget A U names R data b i)
  have right := nested_comp_forget (nativeCoefficientAt_forget A V names R data b i)
    (nestedContextAt_forget (names i) (inside i) S ((admissibleDataChange b).obj data).obj)
  have middle := congrArg (fun F => inclusion ⋙ F) (Context.coefficientSquare (inside i) b)
  exact left.trans (middle.trans right.symm)

/-- The two row composites agree on the actual contexts and independent model fibers. -/
theorem nestedContextRows_coefficient :
    nestedContextRows A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data.obj ≫
      nativeCoefficientRows A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R data b =
    nativeCoefficientRows A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R data b ≫
      nestedContextRows A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials)
        S ((admissibleDataChange b).obj data).obj := by
  apply NatTrans.ext
  funext i
  apply Cat.ext
  exact nestedContextAt_coefficient_square A inside names R data b i.unop

/-- The entire fixed total functors commute, including their maps on all original theory/state arrows. -/
theorem nestedContextCoefficientSquare :
    nestedContextRestriction A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data.obj ⋙
      nativeTotalCoefficientChange A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R data b =
    nativeTotalCoefficientChange A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R data b ⋙
      nestedContextRestriction A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials)
        S ((admissibleDataChange b).obj data).obj := by
  simpa only [nestedContextRestriction_eq, nativeTotalCoefficientChange_eq] using
    NativeFixedReduct.ordinaryTotalSquare
      (nestedContextRows_coefficient A inside names (@kept) (@treesU) (@treesV)
        (@keptRelations) (@keptPartials) R data b)

/-- The actual context/coefficient interchange on the whole retained fixed total category. -/
def nestedContextCoefficientIso :
    nestedContextRestriction A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data.obj ⋙
      nativeTotalCoefficientChange A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R data b ≅
    nativeTotalCoefficientChange A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R data b ⋙
      nestedContextRestriction A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials)
        S ((admissibleDataChange b).obj data).obj :=
  eqToIso (nestedContextCoefficientSquare A inside names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R data b)

/-- The actual whole interchange acts on semantic changes and all their invertible comparisons. -/
def nestedContextCoefficientChanges :=
  mapChangesIso (nestedContextCoefficientIso A inside names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R data b)

/-- Every finite chain receives the same actual context/coefficient interchange at its vertices. -/
def nestedContextCoefficientNerve (n : ℕ) :=
  changeNerveMapIso (nestedContextCoefficientIso A inside names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R data b) n

end AllTheories
end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
