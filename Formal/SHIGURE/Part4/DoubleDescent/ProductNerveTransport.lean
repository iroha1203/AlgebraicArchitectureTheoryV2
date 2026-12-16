import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveData

/-! # Transport and recovery of families in Theorem 10.6

## Implementation notes

Evaluating an isomorphism with `atIndex` retains the transition square
needed to transport the equations at that index. For morphism recovery
we use the product of the comparison functors on charts or overlaps.
Each component has its own source and target categories.
-/

noncomputable section
namespace SHIGURE.Transition.Family
open CategoryTheory
universe w u v u' v' a b
variable {I : Type w} {C : I → Type u} {D : I → Type u'}
  [∀ i, Category.{v} (C i)] [∀ i, Category.{v'} (D i)]
  (p q : ∀ i, C i ⥤ D i)
  (P : ∀ i, ObjectProperty (Data (p i) (q i)))

/-- Transport lemma for Theorem 10.6. Invariance of the one-direction
equations under isomorphism at each index lets us transport the entire
family of equations along a simultaneous isomorphism. -/
theorem transport
    (h : ∀ i, ∀ {X Y : Data (p i) (q i)}, (X ≅ Y) → P i X → P i Y)
    {X Y : Raw p q} (e : X ≅ Y) (hX : valid p q P X) : valid p q P Y :=
  fun i => h i ((atIndex p q i).mapIso e) (hX i)

/-- Morphism recovery lemma for Theorem 10.6. Fullness and faithfulness
from Theorem 10.3 at each index give unique recovery of arbitrary families
of morphisms, including the maps comparing two orders of descent. -/
theorem pi_fullyFaithful {A : I → Type u} {B : I → Type u'}
    [∀ i, Category.{v} (A i)] [∀ i, Category.{v'} (B i)]
    (R : ∀ i, A i ⥤ B i) (h : ∀ i, (R i).Full) (f : ∀ i, (R i).Faithful) :
    (Functor.pi R).Full ∧ (Functor.pi R).Faithful := by
  constructor
  · constructor
    intro X Y g
    letI : ∀ i, (R i).Full := h
    exact ⟨fun i => (R i).preimage (X := X i) (Y := Y i) (g i),
      funext fun i => (R i).map_preimage (X := X i) (Y := Y i) (g i)⟩
  · constructor
    intro X Y g k eq
    letI : ∀ i, (R i).Faithful := f
    exact funext fun i => (R i).map_injective (X := X i) (Y := Y i) (congrFun eq i)

end SHIGURE.Transition.Family
