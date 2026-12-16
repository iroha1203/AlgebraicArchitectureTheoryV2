import Formal.SHIGURE.Part4.DoubleDescent.InclusionData
import Formal.SHIGURE.Part4.DoubleDescent.InclusionPull

/-!
# Pairwise data on the original overlaps of Definition 10.2

Use the chosen intersections of the given preorder. In particular this
works with Chapter 3's declaration intersection and its inclusion proofs.
The base needs only a preorder. Keeping the chosen representative and
both legs gives the original reducts without transporting between
equivalent choices of greatest lower bounds.
-/

noncomputable section
namespace SHIGURE.Inclusion
open CategoryTheory Opposite
universe u v w t
variable {C : Type u} [Preorder C]

/-- Chosen intersections in the base preorder. -/
structure Meets (C : Type u) [Preorder C] where
  /-- Intersection of two patches. -/
  inter : C → C → C
  /-- First inclusion. -/
  left (X Y : C) : inter X Y ≤ X
  /-- Second inclusion. -/
  right (X Y : C) : inter X Y ≤ Y
  /-- Every common subcontext factors through the intersection. -/
  inside {X Y Z : C} : Z ≤ X → Z ≤ Y → Z ≤ inter X Y

variable (F : Cᵒᵖ ⥤ Cat.{v,w}) (m : Meets C) {I : Type t} (U : I → C)

/-- The actual intersection of three patches. -/
abbrev triple (i j l : I) := m.inter (m.inter (U i) (U j)) (U l)

/-- The pairwise overlap maps and just the unit and triple equations at the intersections. -/
structure Pairs where
  /-- Local realizations. -/
  obj (i : I) : Fiber F (U i)
  /-- The map is directed from patch j to patch i. -/
  iso (i j : I) :
    (res F (m.right (U i) (U j))).obj (obj j) ≅ (res F (m.left (U i) (U j))).obj (obj i)
  /-- The self-overlap is the identity. -/
  unit (i : I) : (iso i i).hom = 𝟙 _
  /-- The sole compatibility condition for three patches is tested on their intersection. -/
  cocycle (i j l : I) :
    let a := m.left (m.inter (U i) (U j)) (U l)
    let b := m.right (m.inter (U i) (U j)) (U l)
    pull F (iso j l).hom (m.inside (a.trans (m.right _ _)) b) ≫
      pull F (iso i j).hom a =
      pull F (iso i l).hom (m.inside (a.trans (m.left _ _)) b)

variable {F m U}

/-- Extend the specified pairwise identifications by restriction. -/
def Pairs.extend (A : Pairs F m U) : Data F U where
  obj := A.obj
  iso i j _ hi hj := (eqToIso (successive F (m.right _ _) (m.inside hi hj) (A.obj j))).symm ≪≫
    (res F (m.inside hi hj)).mapIso (A.iso i j) ≪≫
    eqToIso (successive F (m.left _ _) (m.inside hi hj) (A.obj i))
  restrict i j _ _ hi hj g :=
    pull_pull F (A.iso i j).hom (m.inside hi hj) g
  unit i _ hi := by
    change pull F (A.iso i i).hom (m.inside hi hi) = _
    rw [A.unit, pull_id]
  cocycle i j l _ hi hj hl := by
    have e := congrArg (fun f => pull F f (m.inside (m.inside hi hj) hl)) (A.cocycle i j l)
    simp only [pull_comp, pull_pull] at e
    exact e

/-- Read the pairwise identifications on the binary intersections. -/
def Data.pairs (m : Meets C) (A : Data F U) : Pairs F m U where
  obj := A.obj
  iso i j := A.iso i j (m.left _ _) (m.right _ _)
  unit i := A.unit i _
  cocycle i j l := by
    dsimp only
    rw [A.restrict, A.restrict, A.restrict]
    exact A.cocycle i j l _ _ _

end SHIGURE.Inclusion
