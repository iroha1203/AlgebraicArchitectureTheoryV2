import Formal.SHIGURE.Part4.DoubleDescent.WholeContextLift

/-! # Carrying the descent equations to the original realization category

## Implementation notes

The two presentations are compared on the raw transitions. A valid
transition in the original presentation is tested after applying this
comparison. The chart maps remain prescribed, including on objects
with nontrivial automorphisms.
-/

noncomputable section
namespace SHIGURE.Transition.Change
open CategoryTheory
universe u v w t a b c d e l k m
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {C' : Type a} [Category.{b} C'] {D' : Type c} [Category.{d} D']
  {A : Type e} [Category.{l} A]
  {p q : C ⥤ D} {p' q' : C' ⥤ D'} {F : C ⥤ C'} {G : D ⥤ D'}
  (L : Change p q p' q' F G) [G.Full] [G.Faithful]
  (P : ObjectProperty (Data p' q'))
  (inv : ∀ {B B'}, (B ≅ B') → P B → P B')
  (X : A ⥤ C) (Y : A ⥤ P.FullSubcategory)
  (i : X ⋙ F ≅ Y ⋙ P.ι ⋙ forget p' q')

/-- Test the equations in the presentation with separate fields. -/
abbrev test : ObjectProperty (Data p q) := fun B => P (L.move B)

/-- The change on checked transitions, using the same chart comparison. -/
def read : (L.test P).FullSubcategory ⥤ P.FullSubcategory :=
  TensorLaws.restrict L.apply _ _ (fun _ => Iff.rfl)

/-- The original comparison with the transition lifted and its equations verified. -/
def liftChecked : A ⥤ (L.test P).FullSubcategory :=
  (L.test P).lift (L.liftCharts X (Y ⋙ P.ι) i) fun Z =>
    inv ((L.liftChartsIso X (Y ⋙ P.ι) i).app Z).symm (Y.obj Z).property

/-- The entire comparison is naturally identified after reading its fields. -/
def liftCheckedIso : L.liftChecked P inv X Y i ⋙ L.read P ≅ Y :=
  NatIso.ofComponents (fun Z => ObjectProperty.isoMk _ ((L.liftChartsIso X (Y ⋙ P.ι) i).app Z))
    (fun f => ObjectProperty.hom_ext _ ((L.liftChartsIso X (Y ⋙ P.ι) i).hom.naturality f))

/-- Transfer effective descent from the field presentation to the actual charts. -/
theorem liftChecked_equiv [F.IsEquivalence] [Y.IsEquivalence] :
    (L.liftChecked P inv X Y i).IsEquivalence := by
  letI : (L.read P).IsEquivalence := L.checked _ _ (fun _ => Iff.rfl) inv
  letI := Functor.isEquivalence_of_iso (L.liftCheckedIso P inv X Y i).symm
  exact Functor.isEquivalence_of_comp_right _ (L.read P)

end SHIGURE.Transition.Change
