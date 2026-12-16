import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverTests
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveTransport

/-! # Transport of coefficient conditions in Theorem 10.6

## Implementation notes

After transporting the diagonal and triple equations, lift the given
isomorphism through the full subcategory and recover its chart maps with
`fullyFaithfulEncode`. This keeps the same local identifications when
testing the pairwise data. Likewise, a test on tensor domains can be
transported before applying the Law test that depends on those domains.
-/

namespace SHIGURE.CoeffPairs.Nerve
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}
  (L : ObjectProperty (Data F f))

/-- An invariant test on pairwise data survives a change of local
identifications of the underlying coefficient transition. -/
theorem checked_of_iso (inv : ∀ {X Y}, (X ≅ Y) → L X → L Y)
    {A B : Raw F f} (e : A ≅ B) : checked L A → checked L B := by
  rintro ⟨hA, hL⟩
  let D : (valid F f).FullSubcategory := ⟨A, hA⟩
  let E : (valid F f).FullSubcategory := ⟨B, transport e hA⟩
  let i : D ≅ E := (valid F f).isoMk e
  let p : pairs D ≅ pairs E := (fullyFaithfulEncode F f).preimageIso i
  exact ⟨E.property, inv p hL⟩

/-- Transport two successive tests along the same pairwise isomorphism,
with the second test evaluated in the full subcategory of the first. -/
theorem both_of_iso (M : ObjectProperty L.FullSubcategory)
    (invL : ∀ {X Y}, (X ≅ Y) → L X → L Y) (invM : ∀ {X Y}, (X ≅ Y) → M X → M Y)
    {A B : Data F f} (e : A ≅ B) : both L M A → both L M B := by
  rintro ⟨hA, hM⟩
  have hB := invL e hA
  let i : (⟨A, hA⟩ : L.FullSubcategory) ≅ ⟨B, hB⟩ := L.isoMk e
  exact ⟨hB, invM i hM⟩

end SHIGURE.CoeffPairs.Nerve
