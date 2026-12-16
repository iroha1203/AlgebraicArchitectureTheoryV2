import Formal.SHIGURE.Part4.DoubleDescent.InclusionRecovery
import Formal.SHIGURE.Part4.DoubleDescent.TransitionData
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # The context direction of Definition 10.4 on actual intersections

## Implementation notes

Use mathlib dependent products for both local objects and arrows,
including when there are no charts. The two restrictions have the
same source family. Their order follows Definition 10.2, from the
second patch of a pair to the first. We test each equation on the
specified intersection in the preorder.
-/

noncomputable section
namespace SHIGURE.Inclusion.Nerve
open CategoryTheory Opposite
universe u v w t
variable {C : Type u} [Preorder C] (F : Cᵒᵖ ⥤ Cat.{v,w}) (m : Meets C)
  {I : Type t} (U : I → C)

/-- The family on all patches. -/
abbrev Charts := ∀ i, Fiber F (U i)

/-- One factor for each ordered pair, including the diagonal. -/
abbrev Overlaps := ∀ a : I × I, Fiber F (m.inter (U a.1) (U a.2))

/-- Restrict the second patch to each overlap. -/
def source : Charts F U ⥤ Overlaps F m U where
  obj X a := (res F (m.right _ _)).obj (X a.2)
  map f a := (res F (m.right _ _)).map (f a.2)
  map_id X := funext fun a => (res F (m.right _ _)).map_id (X a.2)
  map_comp f g := funext fun a => (res F (m.right _ _)).map_comp (f a.2) (g a.2)

/-- Restrict the first patch to each overlap. -/
def target : Charts F U ⥤ Overlaps F m U where
  obj X a := (res F (m.left _ _)).obj (X a.1)
  map f a := (res F (m.left _ _)).map (f a.1)
  map_id X := funext fun a => (res F (m.left _ _)).map_id (X a.1)
  map_comp f g := funext fun a => (res F (m.left _ _)).map_comp (f a.1) (g a.1)

/-- Transition isomorphisms before imposing the equations. -/
abbrev Raw := Transition.Data (source F m U) (target F m U)

variable {F m U}

/-- Read a single overlap isomorphism. -/
def edge (A : Raw F m U) (i j : I) :
    (res F (m.right (U i) (U j))).obj (A.obj j) ≅
    (res F (m.left (U i) (U j))).obj (A.obj i) :=
  Pi.isoApp A.iso (i, j)

/-- Check exactly the unit and triple conditions of Definition 10.2. -/
def valid (F : Cᵒᵖ ⥤ Cat.{v,w}) (m : Meets C) (U : I → C) :
    ObjectProperty (Raw F m U) := fun A =>
  (∀ i, (edge A i i).hom = 𝟙 _) ∧
  ∀ i j l,
    let a := m.left (m.inter (U i) (U j)) (U l)
    let b := m.right (m.inter (U i) (U j)) (U l)
    pull F (edge A j l).hom (m.inside (a.trans (m.right _ _)) b) ≫
      pull F (edge A i j).hom a =
      pull F (edge A i l).hom (m.inside (a.trans (m.left _ _)) b)

/-- The checked transition yields the original pair data. -/
def pairs (A : (valid F m U).FullSubcategory) : Pairs F m U :=
  ⟨A.obj.obj, edge A.obj, A.property.1, A.property.2⟩

/-- Use the chosen binary intersections to form the transition. -/
def pack (A : Pairs F m U) : (valid F m U).FullSubcategory :=
  ⟨⟨A.obj, Pi.isoMk (fun a => A.iso a.1 a.2)⟩, A.unit, A.cocycle⟩

/-- No identification is lost on forming the transition. -/
theorem pairs_pack (A : Pairs F m U) : pairs (pack A) = A := rfl

/-- Every checked transition is recovered componentwise. -/
theorem pack_pairs (A : (valid F m U).FullSubcategory) : pack (pairs A) = A := rfl

end SHIGURE.Inclusion.Nerve
