import Formal.SHIGURE.Part4.DoubleDescent.TransitionFull
import Formal.SHIGURE.Part4.DoubleDescent.TransitionEssential
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsRestriction

/-! # Changing charts and overlaps in Theorem 10.6

## Implementation notes

An overlap object in this argument is always prescribed by its chart.
Only full faithfulness is used on overlaps. Separate the lifting of
isomorphisms and arrows from the question whether the unit and cocycle
equations can be tested after applying the comparison.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {C' : Type u'} [Category.{v'} C'] {D' : Type w'} [Category.{t'} D']
  {p q : C ⥤ D} {p' q' : C' ⥤ D'}

namespace Change
variable {F : C ⥤ C'} {G : D ⥤ D'} (L : Change p q p' q' F G)
  [F.IsEquivalence] [G.Full] [G.Faithful]

/-- Transport is an equivalence of the categories of transitions and all their arrows. -/
theorem isEquivalence : L.apply.IsEquivalence where
  faithful := L.faithful
  full := L.full
  essSurj := L.essSurj

/-- Restrict the equivalence to transitions satisfying the descent equations
when those equations can be checked on the new charts. -/
theorem checked (P : ObjectProperty (Data p q)) (Q : ObjectProperty (Data p' q'))
    (test : ∀ A, P A ↔ Q (L.move A))
    (transport : ∀ {A B}, (A ≅ B) → Q A → Q B) :
    (TensorLaws.restrict L.apply P Q test).IsEquivalence := by
  letI := L.isEquivalence
  exact TensorLaws.restrict_isEquivalence L.apply P Q test transport

end Change
end SHIGURE.Transition
