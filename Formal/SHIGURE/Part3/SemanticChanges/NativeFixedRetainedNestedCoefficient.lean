import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedTotal
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.NativeOrdinaryTotalSquare

/-! # Coefficient change commutes with supported ordinary retained context restriction -/
universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x


variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  {U V : ChosenContextFamily ident} (inside : U ≤ V)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i)) (B := A.presentation i)
      (names i) (names i) (U.val i)) (U.val l))
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i)) (B := A.presentation i)
      (names i) (names i) (V.val i)) (V.val l))
  {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : TensorStructure R K)

/-- Paste two commuting forgetful squares to compare coefficient change and nested restriction on
underlying models in Setting 7.1. -/
private theorem pasteForget {C D E C' D' E' : Type*}
    [Category C] [Category D] [Category E] [Category C'] [Category D'] [Category E']
    {F : C ⥤ D} {G : D ⥤ E} {I : C ⥤ C'} {Q : D ⥤ D'} {P : E ⥤ E'}
    {F' : C' ⥤ D'} {G' : D' ⥤ E'}
    (first : F ⋙ Q = I ⋙ F') (second : G ⋙ P = Q ⋙ G') :
    (F ⋙ G) ⋙ P = I ⋙ (F' ⋙ G') := by
  rw [Functor.assoc, second, ← Functor.assoc, first, Functor.assoc]

/-- Restriction and coefficient change on actual fixed fibers satisfy the original native square. -/
theorem nestedContextAt_coefficient_square (i : J) :
    nestedContextAt (names i) (inside i) R data ⋙ coefficientAt ident U names b data i =
      coefficientAt ident V names b data i ⋙
        nestedContextAt (names i) (inside i) S ((fixedDataChange b).obj data) := by
  apply RetainedPointwise.fixed_native_functor_eq
    (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names i)) (names i) (U.val i)) S
    (RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names i))
      (names i) (U.val i) S ((fixedDataChange b).obj data))
  let inclusion : Models ident V names R data i ⥤ TensorTheory.Models (V.val i).selected R :=
    Functor.Fiber.fiberInclusion
  have left := pasteForget (nestedContextAt_forget (names i) (inside i) R data)
    (coefficientAt_forget ident U names b data i)
  have right := pasteForget (coefficientAt_forget ident V names b data i)
    (nestedContextAt_forget (names i) (inside i) S ((fixedDataChange b).obj data))
  have middle := congrArg (fun F => inclusion ⋙ F) (Context.coefficientSquare (inside i) b)
  exact left.trans (middle.trans right.symm)

/-- The two composites on actual rows agree at all theory indices. -/
theorem nestedContextRows_coefficient :
    nestedContextRows ident inside names (@kept) (@treesU) (@treesV) R data ≫
        coefficientTransformation ident U names (@kept) (@treesU) b data =
      coefficientTransformation ident V names (@kept) (@treesV) b data ≫
        nestedContextRows ident inside names (@kept) (@treesU) (@treesV) S ((fixedDataChange b).obj data) := by
  apply NatTrans.ext
  funext i
  apply Cat.ext
  exact nestedContextAt_coefficient_square ident inside names b data i.unop

/-- The two composites agree on the whole actual category, including every state arrow. -/
theorem nestedContextCoefficientSquare :
    nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) R data ⋙
        totalCoefficientChange ident U names (@kept) (@treesU) b data =
      totalCoefficientChange ident V names (@kept) (@treesV) b data ⋙
        nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) S
          ((fixedDataChange b).obj data) := by
  simpa only [nestedContextRestriction_eq, totalCoefficientChange] using
    NativeFixedReduct.ordinaryTotalSquare
      (nestedContextRows_coefficient ident inside names (@kept) (@treesU) (@treesV) b data)

/-- The actual whole interchange gives the comparison on all ordinary retained fixed changes. -/
noncomputable def nestedContextCoefficientIso :
    nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) R data ⋙
        totalCoefficientChange ident U names (@kept) (@treesU) b data ≅
      totalCoefficientChange ident V names (@kept) (@treesV) b data ⋙
        nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) S
          ((fixedDataChange b).obj data) :=
  eqToIso (nestedContextCoefficientSquare ident inside names (@kept) (@treesU) (@treesV) b data)

/-- Restriction and coefficient change compare on semantic changes and invertible comparisons. -/
noncomputable def nestedContextCoefficientChanges :=
  mapChangesIso (nestedContextCoefficientIso ident inside names (@kept) (@treesU) (@treesV) b data)

/-- The same actual comparison acts on all finite chains. -/
noncomputable def nestedContextCoefficientNerve (n : ℕ) :=
  changeNerveMapIso (nestedContextCoefficientIso ident inside names (@kept) (@treesU) (@treesV) b data) n

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
