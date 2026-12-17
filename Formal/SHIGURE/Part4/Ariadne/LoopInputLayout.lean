import Formal.SHIGURE.Part4.Ariadne.LoopInputData
import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # Which names can move in Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

/-- Initially fix just the original vertex. -/
def fixed : Closed cells where
  vertices := Set.univ
  edges := ∅
  faces := ∅
  triples := ∅
  edge _ h := h.elim
  face _ h := h.elim
  triple _ h := h.elim

/-- Only b is conditional on permission. -/
def design : Layout cells where
  P := fixed
  candidates := {loop .b}
  outside _ _ h := h.elim

/-- The unique permission. -/
def b : design.Candidate := ⟨loop .b,rfl⟩

/-- All candidates coincide with this one. -/
theorem candidate_only (d : design.Candidate) : d = b := Subtype.ext d.property

/-- Only two scopes occur in the table. -/
theorem scopes (S : Set design.Candidate) : S = ∅ ∨ S = Set.univ := by
  by_cases h : b ∈ S
  · exact .inr (Set.eq_univ_of_forall fun d => by rw [candidate_only d]; exact h)
  · left
    ext d
    rw [candidate_only d]
    simp [h]

/-- The reflection is internal and always allowed. -/
theorem eligible : loop .a ∈ design.always := by
  refine ⟨fun h => h.elim, fun h => ?_⟩
  have e : loop .a = loop .b := h
  cases e

end SHIGURE.Ariadne.DoubleLoop
