import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedFibers
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedNativeData
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedFiberPointwiseComparison

/-! # Nested context restriction on all retained fixed specified rows -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x

/-- Paste two forgetful squares at their common native model category. -/
theorem nested_comp_forget {C D E C' D' E' : Type*}
    [Category C] [Category D] [Category E] [Category C'] [Category D'] [Category E']
    {F : C ⥤ D} {G : D ⥤ E} {I : C ⥤ C'} {Q : D ⥤ D'} {P : E ⥤ E'}
    {F' : C' ⥤ D'} {G' : D' ⥤ E'}
    (first : F ⋙ Q = I ⋙ F') (second : G ⋙ P = Q ⋙ G') :
    (F ⋙ G) ⋙ P = I ⋙ (F' ⋙ G') := by
  rw [Functor.assoc, second, ← Functor.assoc, first, Functor.assoc]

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

/-- Actual nested fixed restriction commutes with every generated theory pullback. -/
theorem nestedContextAt_square {i l : J} (f : i ⟶ l) :
    pullback A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R data f ⋙
        nestedContextAt (names i) (inside i) R data =
      nestedContextAt (names l) (inside l) R data ⋙
        pullback A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R data f := by
  apply fixed_native_functor_eq
    (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
      (names i) (U.val i)) R
    (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      (names i) (U.val i) R data)
  let inclusion : Models A V names R data l ⥤ Specified.Models (V.val l).selected R :=
    Functor.Fiber.fiberInclusion
  have left := nested_comp_forget
    (pullback_forget A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R data f)
    (nestedContextAt_forget (names i) (inside i) R data)
  have right := nested_comp_forget
    (nestedContextAt_forget (names l) (inside l) R data)
    (pullback_forget A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R data f)
  have native := congrArg Cat.Hom.toFunctor ((nestedNativeContextRows A inside R).naturality f.op)
  exact left.trans ((congrArg (fun F => inclusion ⋙ F) native).trans right.symm)

/-- The actual context restriction on the entire retained fixed row at any coefficient. -/
def nestedContextRows :
    rows A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R data ⟶
      rows A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R data where
  app i := (nestedContextAt (names i.unop) (inside i.unop) R data).toCatHom
  naturality {_ _} f := by
    apply Cat.ext
    exact nestedContextAt_square A inside names (@kept) (@treesU) (@treesV)
      (@keptRelations) (@keptPartials) R data f.unop

/-- Forgetting fixedness identifies the actual nested fixed restriction with native context restriction. -/
theorem nestedContextRows_forget :
    nestedContextRows A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data ≫
      forgetTransformation A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R data =
    forgetTransformation A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R data ≫
      nestedNativeContextRows A inside R := by
  apply NatTrans.ext
  funext i
  apply Cat.ext
  exact nestedContextAt_forget (names i.unop) (inside i.unop) R data

/-- The context/theory cell uses the original native object transport at every fixed model. -/
def nestedContextChi {i l : J} (f : i ⟶ l) :
    pullback A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R data f ⋙
        nestedContextAt (names i) (inside i) R data ≅
      nestedContextAt (names l) (inside l) R data ⋙
        pullback A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R data f :=
  TensorTheory.FixedRetained.fiberPointwiseComparison
    (nestedContextAt_square A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data f)
    (fun Y => Functor.congr_obj
      (congrArg Cat.Hom.toFunctor ((nestedNativeContextRows A inside R).naturality f.op)) Y.val)

/-- The context comparison is exactly the cell of the actual nested fixed row. -/
theorem nestedContextChi_eq_row_cell {i l : J} (f : i ⟶ l) :
    nestedContextChi A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R data f =
      Cat.Hom.toNatIso (eqToIso ((nestedContextRows A inside names (@kept) (@treesU) (@treesV)
        (@keptRelations) (@keptPartials) R data).naturality f.op)) := by
  unfold nestedContextChi
  rw [TensorTheory.FixedRetained.fiberPointwiseComparison_eqToIso]
  exact (TensorTheory.FixedRetained.cat_eqToNatIso
    ((nestedContextRows A inside names (@kept) (@treesU) (@treesV)
      (@keptRelations) (@keptPartials) R data).naturality f.op)).symm

end AllTheories
end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
