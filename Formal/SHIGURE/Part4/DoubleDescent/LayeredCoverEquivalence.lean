import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverTests

/-! # Equivalences for coefficient transitions with additional tests

## Implementation notes

In Definition 10.4 every compatible family of local maps must survive the
tests. Composing with the full subcategory inclusions reduces this assertion
to full faithfulness of the original encoding and of the inclusions. For
objects we recover the tested datum itself. Transport along an arbitrary
isomorphism would require an extra stability assumption on the tests.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}
  (L : ObjectProperty (Data F f))

/-- Encoding coefficient descent data as transitions preserves the full
subcategory cut out by any additional test on the pairwise data. -/
theorem includePairs_equiv : (includePairs L).IsEquivalence := by
  have ff : (includePairs L).FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (F := includePairs L) (G := (checked L).ι)
      ((L.fullyFaithfulι.comp (fullyFaithfulEncode F f)).comp (valid F f).fullyFaithfulι)
  refine ⟨ff.faithful, ff.full, (includePairs L).essSurj_of_surj ?_⟩
  intro A
  obtain ⟨h, hL⟩ := A.property
  let B : (valid F f).FullSubcategory := ⟨A.obj, h⟩
  refine ⟨⟨pairs B, hL⟩, ?_⟩
  apply ObjectProperty.FullSubcategory.ext
  exact congrArg (fun D : (valid F f).FullSubcategory => D.obj) (pack_pairs B)

/-- Combining two successive tests gives an equivalent category, even
when the second test uses the proof of the first. -/
theorem flatten_equiv (M : ObjectProperty L.FullSubcategory) :
    (flatten L M).IsEquivalence := by
  have ff : (flatten L M).FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (F := flatten L M) (G := (both L M).ι)
      (M.fullyFaithfulι.comp L.fullyFaithfulι)
  refine ⟨ff.faithful, ff.full, (flatten L M).essSurj_of_surj ?_⟩
  intro A
  obtain ⟨h, hM⟩ := A.property
  exact ⟨⟨⟨A.obj, h⟩, hM⟩, rfl⟩

end SHIGURE.CoeffPairs.Nerve
