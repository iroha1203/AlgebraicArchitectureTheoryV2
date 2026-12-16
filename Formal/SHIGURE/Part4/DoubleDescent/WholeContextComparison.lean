import Formal.SHIGURE.Part4.DoubleDescent.WholeContextData

/-! # The original declaration comparison with every local map retained

## Implementation notes

For each global object use the given restriction on the whole model
at every chart. The natural comparison with the strict presentation
supplies both endpoint identifications on each pair. This lets us
lift the overlaps without changing any of those chart objects.
-/

noncomputable section
namespace SHIGURE.WholeContext.Presentation
open CategoryTheory DeclFields
universe u v w t a b c d e l k m
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
  {R : Rules.{u,v,w,t} P C} {U : DeclarationContext P}
  (D : Presentation.{u,v,w,t,a,b} R) (K : DeclarationCover U)

/-- The prescribed restrictions, before inserting any overlap comparisons. -/
def patches : D.model U ⥤ D.Charts K := Functor.pi' fun i => D.cut (K.subset i)

/-- Read the same chart family in the two presentations. -/
def patchesIso :
    D.patches K ⋙ (Functor.pi fun i => D.read (K.piece i)) ≅
      (D.read U ⋙ Inclusion.Nerve.fields R K) ⋙
        (Inclusion.Nerve.valid (presheaf R) (Inclusion.Native.meets P) K.piece).ι ⋙
        Transition.forget _ _ :=
  NatIso.pi' fun i => D.square (K.subset i)

/-- The original charts with their recovered overlap identifications. -/
def compare : D.model U ⥤ (D.valid K).FullSubcategory := by
  letI : ∀ z, (D.read (intersection K z)).IsEquivalence := fun _ => D.equiv _
  exact (D.change K).liftChecked _ Inclusion.Nerve.transport
    (D.patches K) (D.read U ⋙ Inclusion.Nerve.fields R K) (D.patchesIso K)

/-- The actual restriction is used at each chart. -/
theorem compare_obj (A : D.model U) (i : K.Index) :
    ((D.compare K).obj A).obj.obj i = (D.cut (K.subset i)).obj A := rfl

/-- The comparison acts by the original declaration restriction on all maps. -/
theorem compare_map {A B : D.model U} (f : A ⟶ B) (i : K.Index) :
    ((D.compare K).map f).hom.app i = (D.cut (K.subset i)).map f := rfl

/-- The original declaration comparison is an equivalence in Theorem 10.6. -/
theorem compare_equiv (M : Transport R) : (D.compare K).IsEquivalence := by
  letI : ∀ z, (D.read (intersection K z)).IsEquivalence := fun _ => D.equiv _
  letI : ∀ i, (D.read (K.piece i)).IsEquivalence := fun _ => D.equiv _
  letI := D.equiv U
  letI := Inclusion.Nerve.fields_equiv R K M
  exact (D.change K).liftChecked_equiv _ Inclusion.Nerve.transport
    (D.patches K) (D.read U ⋙ Inclusion.Nerve.fields R K) (D.patchesIso K)

end SHIGURE.WholeContext.Presentation
