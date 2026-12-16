import Formal.SHIGURE.Part4.Ariadne.RepairEquivalence
import Formal.SHIGURE.Part4.Ariadne.ScopeExample

/-! # A nonidentity reidentification on forbidden loops in Theorem 11.5

## Implementation notes

Every edge is forbidden but the vertex itself is free. Thus the
same nontrivial vertical automorphism acts on both ends of every
loop. Forcing each endpoint of a forbidden edge to be fixed would
incorrectly delete this automorphism.
-/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u

/-- No fixed vertices and both loops potential candidates. -/
def freeLayout : Layout cells where
  P := {
    vertices := ∅
    edges := ∅
    faces := ∅
    triples := ∅
    edge := fun _ h => False.elim h
    face := fun _ h => False.elim h
    triple := fun _ h => False.elim h
  }
  candidates := Set.univ
  outside _ _ h := False.elim h

variable (G : Type u) [CommGroup G]

/-- With identity comparison the reference operations give a repair
even in the empty scope. -/
def staticRepair : Repair (frame (1 : G)) freeLayout ∅ where
  lift := (selection G).lift
  op := (selection G).base
  over := (selection G).over
  factor _ := rfl
  face f := ((frame (1 : G)).delta_zero_iff f).mp ((delta_iff 1 f).mpr rfl)
  fixed _ _ := rfl
  forbidden _ _ := rfl

variable {G}

/-- The same vertex action commutes with both identity loops. -/
def loopAction (g : G) : staticRepair G ⟶ staticRepair G where
  app x := (selection G).vertical (coordinate x g)
  fixed _ h := False.elim h
  square e := by
    change (selection G).base e ≫ g = (g : G) ≫ (selection G).base e
    rw [base_eq_id, Category.id_comp, Category.comp_id]

/-- Passing to solution arrows does not collapse a nonidentity component. -/
theorem detected_action (g : G) (h : g ≠ 1) :
    (solveFunctor (frame (1 : G)) freeLayout ∅).map (loopAction g) ≠ 𝟙 _ := by
  intro e
  rw [← (solveFunctor (frame (1 : G)) freeLayout ∅).map_id] at e
  have he : loopAction g = 𝟙 (staticRepair G) :=
    (reidentEquiv (staticRepair G) (staticRepair G)).injective e
  exact h (congrArg (fun a : Reident (staticRepair G) (staticRepair G) =>
    arrow (a.app vertex)) he)

end SHIGURE.Ariadne.ReferenceExample
