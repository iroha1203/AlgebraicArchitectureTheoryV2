import Formal.SHIGURE.Part4.Ariadne.BlocksExample
import Formal.SHIGURE.Part4.Ariadne.FiberData

/-! # An empty public relation with both loops fixed -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Blocks Fiber
universe u
variable (k : Type u) [Field k]

/-- Freeze the entire one-skeleton, leaving the face equation to be tested. -/
def frozen : Layout cells where
  P := {
    vertices := Set.univ
    edges := Set.univ
    faces := ∅
    triples := ∅
    edge := boundary.edge
    face := fun _ h => False.elim h
    triple := fun _ h => False.elim h
  }
  candidates := ∅
  outside _ h := False.elim h

/-- Vary the actual comparison while keeping both reference edges fixed. -/
def frozenSystem (a : k) :=
  actual k (scalar_linear k) frozen ∅ (Closed.whole cells) (frame (Multiplicative.ofAdd a))
    (fun _ h => False.elim h)

/-- Every relative correction vanishes on this same piece. -/
theorem frozen_zero (h : Space.C1 k frozen.P (Closed.whole cells) (selection (Multiplicative k))) :
    h = 0 := by
  apply Subtype.ext
  funext e
  exact (Piece.mem_relative _ _ _).mp h.property e trivial

/-- The signed demand detects the actual comparison in the field. -/
theorem frozen_target (a : k) : (frozenSystem k a).r = 0 ↔ a = 0 := by
  change -LocalKernel.defect frozen.P (Closed.whole cells) (frame (Multiplicative.ofAdd a))
    (fun _ h => False.elim h) = 0 ↔ _
  rw [neg_eq_zero]
  constructor
  · intro h
    have e := congrFun (congrArg Subtype.val h) ⟨(), trivial⟩
    exact (delta_iff (Multiplicative.ofAdd a) ()).mp e
  · intro h
    apply Subtype.ext
    funext f
    exact (delta_iff (Multiplicative.ofAdd a) f.val).mpr h

end SHIGURE.Ariadne.ReferenceExample
