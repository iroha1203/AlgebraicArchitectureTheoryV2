import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedFibers
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedNativeData
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedFiberPointwiseComparison

/-! # Nested ordinary tensor restriction on all retained fixed rows -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x


/-- Paste the two forgetful identities for theory pullback and nested restriction to check their
compatibility in Setting 7.1. -/
private theorem pasteForget {C D E C' D' E' : Type*}
    [Category C] [Category D] [Category E] [Category C'] [Category D'] [Category E']
    {F : C ⥤ D} {G : D ⥤ E} {I : C ⥤ C'} {Q : D ⥤ D'} {P : E ⥤ E'}
    {F' : C' ⥤ D'} {G' : D' ⥤ E'}
    (first : F ⋙ Q = I ⋙ F') (second : G ⋙ P = Q ⋙ G') :
    (F ⋙ G) ⋙ P = I ⋙ (F' ⋙ G') := by
  rw [Functor.assoc, second, ← Functor.assoc, first, Functor.assoc]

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
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)


/-- Nested context restriction commutes with every original native fixed theory pullback. -/
theorem nestedContextAt_square {i l : J} (f : i ⟶ l) :
    pullback ident V names (@kept) (@treesV) R data f ⋙ nestedContextAt (names i) (inside i) R data =
      nestedContextAt (names l) (inside l) R data ⋙ pullback ident U names (@kept) (@treesU) R data f := by
  apply RetainedPointwise.fixed_native_functor_eq
    (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names i)) (names i) (U.val i)) R
    (RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names i)) (names i) (U.val i) R data)
  let inclusion : Models ident V names R data l ⥤ TensorTheory.Models (V.val l).selected R :=
    Functor.Fiber.fiberInclusion
  have left := pasteForget (pullback_forget ident V names (@kept) (@treesV) R data f)
    (nestedContextAt_forget (names i) (inside i) R data)
  have right := pasteForget (nestedContextAt_forget (names l) (inside l) R data)
    (pullback_forget ident U names (@kept) (@treesU) R data f)
  have native := congrArg Cat.Hom.toFunctor ((nestedNativeContextRows ident inside R).naturality f.op)
  exact left.trans ((congrArg (fun F => inclusion ⋙ F) native).trans right.symm)

/-- The entire actual fixed row restriction includes all original theory indices. -/
noncomputable def nestedContextRows :
    rows ident V names (@kept) (@treesV) R data ⟶ rows ident U names (@kept) (@treesU) R data where
  app i := (nestedContextAt (names i.unop) (inside i.unop) R data).toCatHom
  naturality {_ _} f := by
    apply Cat.ext
    exact nestedContextAt_square ident inside names (@kept) (@treesU) (@treesV) R data f.unop

/-- Forgetting the fixedness proofs retains the original native context transfer. -/
theorem nestedContextRows_forget :
    nestedContextRows ident inside names (@kept) (@treesU) (@treesV) R data ≫
        forgetTransformation ident U names (@kept) (@treesU) R data =
      forgetTransformation ident V names (@kept) (@treesV) R data ≫ nestedNativeContextRows ident inside R := by
  apply NatTrans.ext
  funext i
  apply Cat.ext
  exact nestedContextAt_forget (names i.unop) (inside i.unop) R data

/-- The fixed context/theory comparison uses the original native point transport on every model. -/
noncomputable def nestedContextChi {i l : J} (f : i ⟶ l) :
    pullback ident V names (@kept) (@treesV) R data f ⋙ nestedContextAt (names i) (inside i) R data ≅
      nestedContextAt (names l) (inside l) R data ⋙ pullback ident U names (@kept) (@treesU) R data f :=
  fiberPointwiseComparison
    (nestedContextAt_square ident inside names (@kept) (@treesU) (@treesV) R data f)
    (fun Y => Functor.congr_obj
      (congrArg Cat.Hom.toFunctor ((nestedNativeContextRows ident inside R).naturality f.op)) Y.val)

/-- The actual fixed comparison is the cell of the original named restriction row. -/
theorem nestedContextChi_eq_row_cell {i l : J} (f : i ⟶ l) :
    nestedContextChi ident inside names (@kept) (@treesU) (@treesV) R data f =
      Cat.Hom.toNatIso (eqToIso
        ((nestedContextRows ident inside names (@kept) (@treesU) (@treesV) R data).naturality f.op)) := by
  unfold nestedContextChi
  rw [fiberPointwiseComparison_eqToIso]
  exact (cat_eqToNatIso
    ((nestedContextRows ident inside names (@kept) (@treesU) (@treesV) R data).naturality f.op)).symm

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
