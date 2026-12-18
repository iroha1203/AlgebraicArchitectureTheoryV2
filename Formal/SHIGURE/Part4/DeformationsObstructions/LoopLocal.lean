import Formal.SHIGURE.Part4.DeformationsObstructions.LoopAutomorphism
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Sites.Sheaf

/-! # Local automorphisms in Proposition 12.18

## Implementation notes

Descent is assumed for arrows on the site of the given local object.
The data retain only self arrows between the chosen restrictions, so
that this hypothesis can be applied before adding the group structure.
The sheaf condition is independent of the later choice of transitions
on the finite intersection diagram.
-/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C]

/-- The restrictions of one object on a site and the restriction
functors on its self arrows, allowing chosen identifications. -/
structure Local (C : Type u) [Category.{v} C] where
  /-- The realization groupoid on each domain. -/
  Obj : Cᵒᵖ → Type r
  /-- Every comparison is invertible. -/
  [cat : ∀ X, Groupoid.{z} (Obj X)]
  /-- The restricted object. -/
  pt : ∀ X, Obj X
  /-- Restriction of comparisons with the same source and target. -/
  cut : ∀ {X Y : Cᵒᵖ}, (X ⟶ Y) → (pt X ⟶ pt X) → (pt Y ⟶ pt Y)
  /-- Restriction preserves identity arrows. -/
  cut_id : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y), cut f (𝟙 _) = 𝟙 _
  /-- Restriction preserves the composition of comparisons. -/
  cut_comp : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y) (a b : pt X ⟶ pt X),
    cut f (a ≫ b) = cut f a ≫ cut f b
  /-- Restriction along the identity. -/
  self : ∀ {X : Cᵒᵖ} (a : pt X ⟶ pt X), cut (𝟙 X) a = a
  /-- Successive restrictions agree. -/
  chain : ∀ {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (a : pt X ⟶ pt X),
    cut (f ≫ g) a = cut g (cut f a)

attribute [instance] Local.cat

namespace Local
variable (L : Local.{u,v,r,z} C)

/-- The presheaf to which descent of arrows applies. -/
def arrows : Cᵒᵖ ⥤ Type z where
  obj X := L.pt X ⟶ L.pt X
  map f := ↾(L.cut f)
  map_id _ := by ext a; exact L.self a
  map_comp f g := by ext a; exact L.chain f g a

end Local

end SHIGURE.Banded.Loop
