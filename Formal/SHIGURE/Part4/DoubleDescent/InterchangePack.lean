import Formal.SHIGURE.Part4.DoubleDescent.InterchangeConditions
import Mathlib.CategoryTheory.Equivalence

/-! # Iteration with the descent equations in Theorem 10.6

## Implementation notes

The two tests use the actual projections. The inverse can therefore
keep the same maps and the same proofs of both tests. No closure of
the tests under change of representative is needed in this step.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type u'} [Category.{v'} E] {H : Type w'} [Category.{t'} H]

namespace Grid
variable (K : Grid C D E H)
  (P : ObjectProperty (Data K.p K.q)) (Q : ObjectProperty (Data K.r K.s))

/-- Regroup the two transitions and the two arrow conditions. -/
def group : K.Checked P Q ⥤ K.Iterated P Q where
  obj := K.pack P Q
  map f := ObjectProperty.homMk
    ⟨ObjectProperty.homMk (K.horizontal.map f.hom), hom_ext f.hom.ver⟩

/-- The local structure map in the iterated presentation. -/
theorem group_map {A B : K.Checked P Q} (f : A ⟶ B) :
    ((K.group P Q).map f).hom.app.hom.app = f.hom.app := rfl

/-- The square for the map of horizontal objects gives the vertical equation. -/
def ungroup : K.Iterated P Q ⥤ K.Checked P Q where
  obj := K.unpack P Q
  map f := ObjectProperty.homMk ⟨f.hom.app.hom.app, f.hom.app.hom.comm,
    congrArg Hom.app f.hom.comm⟩

/-- The same map underlies the simultaneous presentation. -/
theorem ungroup_map {A B : K.Iterated P Q} (f : A ⟶ B) :
    ((K.ungroup P Q).map f).hom.app = f.hom.app.hom.app := rfl

/-- Equivalence in the first order, before descending the local objects. -/
def first : K.Checked P Q ≌ K.Iterated P Q where
  functor := K.group P Q
  inverse := K.ungroup P Q
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end Grid
end SHIGURE.Transition
