import Formal.SHIGURE.Part4.DeformationsObstructions.LoopCompose

/-! # The correction groupoid of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} {g : Transitions D}
  {A B : Region U} {i j k l : I}
namespace Fixed
variable {x y z : Fixed g}

/-- The groupoid of coherent corrections and local vertex comparisons. -/
instance groupoid : Groupoid (Fixed g) where
  Hom x y := Arrow x y
  id := identity
  comp := compose
  id_comp f := ext fun i => Category.id_comp (f.app i)
  comp_id f := ext fun i => Category.comp_id (f.app i)
  assoc a b c := ext fun i => Category.assoc (a.app i) (b.app i) (c.app i)
  inv := reverse
  inv_comp f := ext fun i => IsIso.inv_hom_id (f.app i)
  comp_inv f := ext fun i => IsIso.hom_inv_id (f.app i)

/-- Coordinate of a comparison at one member. -/
def component (f : x ⟶ y) (i : I) := Arrow.app f i

/-- The groupoid structure uses the original composition at each vertex. -/
theorem component_comp (f : x ⟶ y) (b : y ⟶ z) (i : I) :
    component (f ≫ b) i = component f i ≫ component b i := rfl

end Fixed

end SHIGURE.Banded.Loop
