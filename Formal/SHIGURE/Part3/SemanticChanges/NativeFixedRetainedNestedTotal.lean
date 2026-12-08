import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedRows

/-! # Actual nested ordinary tensor transport on each whole retained fixed total -/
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
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

/-- The original whole total action is the CoGrothendieck map of the actual fixed context row. -/
noncomputable def nestedContextRestriction :
    Total ident V names (@kept) (@treesV) R data ⥤ Total ident U names (@kept) (@treesU) R data :=
  NativeFixedReduct.canonicalOrdinaryMap (nestedContextRows ident inside names (@kept) (@treesU) (@treesV) R data)

/-- The entire context restriction uses the original CoGrothendieck action. -/
theorem nestedContextRestriction_eq :
    nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) R data =
      Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange
        (nestedContextRows ident inside names (@kept) (@treesU) (@treesV) R data)) := rfl

/-- Forgetting only the fixedness proofs recovers the actual original native whole context restriction. -/
theorem nestedContextRestriction_forget :
    nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) R data ⋙
        forgetTotal ident U names (@kept) (@treesU) R data =
      forgetTotal ident V names (@kept) (@treesV) R data ⋙ chosenModelRestriction ident inside R := by
  let restriction := nestedContextRows ident inside names (@kept) (@treesU) (@treesV) R data
  let native := nestedNativeContextRows ident inside R
  let forgetV := forgetTransformation ident V names (@kept) (@treesV) R data
  let forgetU := forgetTransformation ident U names (@kept) (@treesU) R data
  change Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange restriction) ⋙
      Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange forgetU) =
    Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange forgetV) ⋙
      Pseudofunctor.CoGrothendieck.map ((chosenContextRows ident R).change (nestedNativeContextArrow ident inside))
  rw [← nestedNativeContextRows_strong ident inside R]
  calc
    _ = Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange (restriction ≫ forgetU)) := by
      rw [NativeFixedReduct.ordinary_change_comp, Pseudofunctor.CoGrothendieck.map_comp_eq]
    _ = Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange (forgetV ≫ native)) :=
      congrArg (fun e => Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange e))
        (nestedContextRows_forget ident inside names (@kept) (@treesU) (@treesV) R data)
    _ = _ := by rw [NativeFixedReduct.ordinary_change_comp, Pseudofunctor.CoGrothendieck.map_comp_eq]

/-- The original fixed comparison recovers the same whole native context restriction on every model and map. -/
noncomputable def nestedContextRestriction_forgetIso :
    nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) R data ⋙
        forgetTotal ident U names (@kept) (@treesU) R data ≅
      forgetTotal ident V names (@kept) (@treesV) R data ⋙ chosenModelRestriction ident inside R :=
  eqToIso (nestedContextRestriction_forget ident inside names (@kept) (@treesU) (@treesV) R data)

/-- Restriction transports the original full changes and their invertible comparisons. -/
noncomputable def nestedContextChanges :=
  mapChanges (nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) R data)

/-- The total context transfer acts on chains of every finite length. -/
noncomputable def nestedContextNerve (n : ℕ) :=
  changeNerveMap (nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) R data) n

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
