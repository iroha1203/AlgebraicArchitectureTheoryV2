import Formal.SHIGURE.Part4.DeformationsObstructions.LoopIdentification

/-! # The full global groupoid of Proposition 12.18

## Implementation notes

Use the full subcategory defined by existence of identifications.
Bundling a chosen identification into each global object would record
more data than the statement requires. The forward comparison chooses
one family for each object, and changeIso compares any two such choices.
-/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} [Groupoid.{w} D.G]

variable (D)

/-- Global objects whose restrictions are isomorphic to the designated
local objects. The isomorphisms are not part of the objects. -/
def locally : ObjectProperty D.G := fun x => Nonempty (Identification D x)

/-- All global arrows between the selected objects are retained. -/
abbrev Global := (locally D).FullSubcategory

/-- The full subcategory inherits the groupoid structure. -/
instance globalGroupoid : Groupoid (Global D) :=
  Groupoid.ofFullyFaithfulToGroupoid (locally D).ι (locally D).fullyFaithfulι

/-- Choose local identifications of the given global objects. -/
abbrev Choices := ∀ x : Global D, Identification D x.obj

/-- There is no need to supply additional data to choose identifications. -/
def choices : Choices D := fun x => Classical.choice x.property

/-- Restriction of global arrows, using the global objects already
specified by the diagram on each intersection. -/
structure View where
  /-- Each global arrow restricts between the corresponding objects. -/
  read : ∀ {x y : D.G} (A : Region U), (x ⟶ y) →
    (D.obj (everywhere A x) ⟶ D.obj (everywhere A y))
  /-- Identities restrict to identities. -/
  id : ∀ (x : D.G) (A : Region U), read A (𝟙 x) = 𝟙 _
  /-- The local composites are the restrictions of the global ones. -/
  comp : ∀ {x y z : D.G} (A : Region U) (f : x ⟶ y) (b : y ⟶ z),
    read A (f ≫ b) = read A f ≫ read A b
  /-- Read on a smaller intersection. -/
  cut : ∀ {x y : D.G} {A B : Region U} (h : B ≤ A) (f : x ⟶ y),
    D.cut h (read A f) = read B f

end SHIGURE.Banded.Loop
