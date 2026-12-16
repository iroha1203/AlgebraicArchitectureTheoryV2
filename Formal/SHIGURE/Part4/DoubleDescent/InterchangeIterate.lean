import Formal.SHIGURE.Part4.DoubleDescent.InterchangeDouble
import Mathlib.CategoryTheory.Equivalence

/-! # Iterating the transitions of Definition 10.4

## Implementation notes

Use the horizontal transition as the chart object for the vertical
transition. In this order the morphism equation for the vertical
isomorphism is exactly (10.1), including the four comparisons.
A product of transition categories would allow two independent local
maps. Iterating instead retains the single family of maps needed for
naturality in Theorem 10.6.
-/

noncomputable section
namespace SHIGURE.Transition.Grid
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type u'} [Category.{v'} E] {H : Type w'} [Category.{t'} H]
  (K : Grid C D E H)

/-- Regard the vertical identification as an isomorphism of horizontal transitions. -/
def iterate : K.Double ⥤ Data K.left.apply K.right.apply where
  obj A := ⟨K.horizontal.obj A, K.lift A⟩
  map f := ⟨K.horizontal.map f, hom_ext f.ver⟩

/-- The chart of the iterated datum retains the horizontal transition. -/
theorem iterate_obj (A : K.Double) : (K.iterate.obj A).obj = K.horizontal.obj A := rfl

/-- The overlap isomorphism is the lift supplied by the mixed square. -/
theorem iterate_iso (A : K.Double) : (K.iterate.obj A).iso = K.lift A := rfl

/-- Iteration preserves the given family of maps with its horizontal equation. -/
theorem iterate_map {A B : K.Double} (f : A ⟶ B) :
    (K.iterate.map f).app = K.horizontal.map f := rfl

/-- Before imposing the two cocycle conditions, iteration recovers all
simultaneous transitions and all their structure maps in Definition 10.4. -/
theorem iterate_isEquivalence : K.iterate.IsEquivalence where
  faithful := ⟨by
    intro A B f g h
    apply map_ext
    exact congrArg (fun k : K.iterate.obj A ⟶ K.iterate.obj B => k.app.app) h⟩
  full := ⟨by
    intro A B f
    have ver := congrArg (fun k : K.left.apply.obj (K.horizontal.obj A) ⟶
      K.right.apply.obj (K.horizontal.obj B) => k.app) f.comm
    exact ⟨⟨f.app.app, f.app.comm, ver⟩, rfl⟩⟩
  essSurj := ⟨fun X => by
    let A : K.Double :=
      ⟨X.obj.obj, X.obj.iso, (forget K.p' K.q').mapIso X.iso, X.iso.hom.comm⟩
    exact ⟨A, ⟨Iso.refl X⟩⟩⟩

end SHIGURE.Transition.Grid
