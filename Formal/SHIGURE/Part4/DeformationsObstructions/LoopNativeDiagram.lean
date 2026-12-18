import Formal.SHIGURE.Part4.DeformationsObstructions.LoopRestrict

/-! # The diagram of native models in Proposition 12.18

## Implementation notes

Theorem 10.3 treats all model arrows. Proposition 12.18 compares
only isomorphisms, hence we take the core in each fiber. Successive
reducts are equal but need not be definitionally equal. The pull of
Chapter 10 inserts the comparison transports on both endpoints.
-/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)
  (p : ∀ i, Models (c.piece i))

/-- Isomorphisms on every declaration intersection, with actual
reducts of the designated local models and all global models. -/
def diagram : Diagram.{u,u,u+1,u+1,u} (patches c) where
  G := Core (Models U)
  Obj A := Core (Models (context c A))
  obj := model c p
  cut := fun h => restrict c p h
  cut_id := by
    intro A B h i
    apply Core.hom_ext
    exact Inclusion.pull_id (modelPresheaf P) (h := available c i)
      (A := chosen c p i.val) (smaller c h)
  cut_comp := by
    intro A B h i j k f g
    apply Core.hom_ext
    exact Inclusion.pull_comp (modelPresheaf P)
      (h := available c i) (k := available c j) (l := available c k)
      (A := chosen c p i.val) (B := chosen c p j.val) (D := chosen c p k.val)
      f.iso.hom g.iso.hom (smaller c h)
  cut_self := by
    intro A i j f
    apply Core.hom_ext
    rw [restrict_hom]
    exact Inclusion.pull_self _ _
  cut_cut := by
    intro A B E h g i j f
    apply Core.hom_ext
    rw [restrict_hom,restrict_hom,restrict_hom]
    exact Inclusion.pull_pull _ _ _ _

/-- The global groupoid consists of all model isomorphisms. -/
instance nativeGroupoid : Groupoid.{u} (diagram c p).G :=
  coreCategory

end Native

end SHIGURE.Banded.Loop
