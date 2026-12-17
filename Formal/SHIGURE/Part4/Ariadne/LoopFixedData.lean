import Formal.SHIGURE.Part4.Ariadne.LoopDivideData

/-! # Fixing both vertices after subdivision in Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

open Subdivision
local notation "D" => layout repeated design

/-- Add only the new vertex to the fixed subpresentation. -/
def pinned : Closed (shape repeated cells) where
  vertices := Set.univ
  edges := (D).P.edges
  faces := (D).P.faces
  triples := (D).P.triples
  edge _ _ := ⟨trivial,trivial⟩
  face _ h := by
    obtain ⟨i,h,_⟩ := h
    exact h.elim
  triple _ h := h.elim

/-- The original candidates are unaltered. -/
def pinnedLayout : Layout (shape repeated cells) where
  P := pinned
  candidates := (D).candidates
  outside := (D).outside

/-- The extra vertex is precisely the missing hypothesis of Theorem 11.12. -/
theorem new_fixed :
    Node.mid ∈ pinnedLayout.P.vertices ∧ Node.mid ∉ (D).P.vertices :=
  ⟨trivial,(free repeated design eligible).1⟩

variable (S : Set design.Candidate)

/-- The same choice of allowed names on the very same frame. -/
abbrev Pinned := Repair (division.frame diagram) pinnedLayout (scope repeated design eligible S)

/-- Fixing the new vertex does not change the lifts or operations on any edge. -/
def sameObjects : Pinned S ≃ Expanded S where
  toFun a := ⟨a.lift,a.op,a.over,a.factor,a.face,a.fixed,a.forbidden⟩
  invFun a := ⟨a.lift,a.op,a.over,a.factor,a.face,a.fixed,a.forbidden⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The object bijection preserves the entire chosen family of operations. -/
theorem same_operations (a : Pinned S) : (sameObjects S a).op = a.op := rfl

end SHIGURE.Ariadne.DoubleLoop
