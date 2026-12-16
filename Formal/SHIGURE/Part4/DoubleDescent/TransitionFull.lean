import Formal.SHIGURE.Part4.DoubleDescent.TransitionChange

/-! # Descent of transition morphisms in Theorem 10.6

## Implementation notes

Theorem 10.3 supplies equivalences on charts and overlaps. We separate
uniqueness from existence to show where each property of these functors
enters. Lifting a chart map and reflecting its square via `Change.square`
works for every morphism of Definition 10.4. Lifting only isomorphisms
would miss the naturality assertion for arbitrary local maps.
-/

namespace SHIGURE.Transition.Change
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {C' : Type u'} [Category.{v'} C'] {D' : Type w'} [Category.{t'} D']
  {p q : C ⥤ D} {p' q' : C' ⥤ D'} {F : C ⥤ C'} {G : D ⥤ D'}

/-- Uniqueness for `Change.apply` in Theorem 10.6 uses only chart faithfulness
from Theorem 10.3, since the overlap equation is a property of the map. -/
theorem faithful (L : Change p q p' q' F G) [F.Faithful] : L.apply.Faithful where
  map_injective := by
    intro A B f g h
    apply hom_ext
    apply F.map_injective
    exact congrArg (fun k : L.apply.obj A ⟶ L.apply.obj B => k.app) h

/-- Existence for `Change.apply` in Theorem 10.6 uses chart fullness to lift
the local map and overlap faithfulness from Theorem 10.3 to reflect its square. -/
theorem full (L : Change p q p' q' F G) [F.Full] [G.Faithful] : L.apply.Full where
  map_surjective := by
    intro A B k
    obtain ⟨f, hf⟩ := F.map_surjective (X := A.obj) (Y := B.obj) k.app
    have comm : p.map f ≫ B.iso.hom = A.iso.hom ≫ q.map f := by
      apply G.map_injective
      apply (L.square (A := A) (B := B) f).mp
      rw [hf]
      exact k.comm
    refine ⟨⟨f, comm⟩, ?_⟩
    apply hom_ext
    exact hf

end SHIGURE.Transition.Change
