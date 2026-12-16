import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveEquivalence

/-! # Coefficient transitions with additional tests in Theorem 10.6

## Implementation notes

The first check is the diagonal and triple equations, the next
check is on the resulting pairwise data. Both are properties of
the same raw transition. This matters for tensors, where the
inclusion Laws refer to subobjects only available after checking
the domain maps. No witness other than the proof of the earlier
property is introduced.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}
  (L : ObjectProperty (Data F f))

/-- Require the pair equations and the tests on those very pairs. -/
def checked : ObjectProperty (Raw F f) :=
  fun A => ∃ h : valid F f A, L (pairs ⟨A, h⟩)

/-- On an original pair datum this checks exactly the additional conditions. -/
theorem checked_iff (D : Data F f) : checked L (pack D).obj ↔ L D :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(pack D).property, h⟩⟩

/-- Combine two successive tests with one predicate on the pairwise data. -/
def both (M : ObjectProperty L.FullSubcategory) : ObjectProperty (Data F f) :=
  fun D => ∃ h : L D, M ⟨D, h⟩

/-- The second test is still evaluated on the very same pair datum. -/
theorem both_iff (M : ObjectProperty L.FullSubcategory) (D : L.FullSubcategory) :
    both L M D.obj ↔ M D :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨D.property, h⟩⟩

/-- Inserting all the conditions keeps every local arrow. -/
def includePairs : L.FullSubcategory ⥤ (checked L).FullSubcategory where
  obj D := ⟨(pack D.obj).obj, (checked_iff L _).mpr D.property⟩
  map g := ObjectProperty.homMk (((encode F f).map g.hom).hom)
  map_id D := ObjectProperty.hom_ext _ (congrArg (fun g => g.hom) ((encode F f).map_id D.obj))
  map_comp g h := ObjectProperty.hom_ext _
    (congrArg (fun k => k.hom) ((encode F f).map_comp g.hom h.hom))

/-- The action of the functor on the original chart maps. -/
theorem includePairs_map {D E : L.FullSubcategory} (g : D ⟶ E) (i : ι) :
    ((includePairs L).map g).hom.app i = ((extend F f).map g.hom).hom i := rfl

/-- Flatten the two tests, keeping the same objects and maps. -/
def flatten (M : ObjectProperty L.FullSubcategory) :
    M.FullSubcategory ⥤ (both L M).FullSubcategory where
  obj D := ⟨D.obj.obj, D.obj.property, D.property⟩
  map g := ObjectProperty.homMk g.hom.hom

/-- The underlying pairwise map of a doubly checked arrow. -/
theorem flatten_map (M : ObjectProperty L.FullSubcategory)
    {A B : M.FullSubcategory} (g : A ⟶ B) : ((flatten L M).map g).hom = g.hom.hom := rfl

end SHIGURE.CoeffPairs.Nerve
