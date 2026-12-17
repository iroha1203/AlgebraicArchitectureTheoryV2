import Formal.SHIGURE.Part4.Ariadne.CycleInputData
import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # Four scopes on the closed path in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

/-- Neither vertex nor either edge is fixed. -/
def emptyPart : Closed cells where
  vertices := ∅
  edges := ∅
  faces := ∅
  triples := ∅
  edge _ h := h.elim
  face _ h := h.elim
  triple _ h := h.elim

/-- Each of the two edges needs permission. -/
def design : Layout cells where
  P := emptyPart
  candidates := Set.univ
  outside _ _ h := h.elim

/-- The first permission. -/
def left : design.Candidate := ⟨e,trivial⟩

/-- The second permission. -/
def right : design.Candidate := ⟨f,trivial⟩

/-- The two permissions are distinct. -/
theorem distinct : left ≠ right := by
  intro h
  cases (show Vertex.s = .t from congrArg (fun d : design.Candidate => d.val.1) h)

/-- Both edge names occur as permissions. -/
theorem candidates (d : design.Candidate) : d = left ∨ d = right :=
  (edges d.val).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

/-- No fifth permission set can occur. -/
theorem scopes (S : Set design.Candidate) :
    S = ∅ ∨ S = {left} ∨ S = {right} ∨ S = Set.univ := by
  by_cases hl : left ∈ S <;> by_cases hr : right ∈ S
  · exact Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall (fun d => by
      rcases candidates d with rfl | rfl <;> assumption))))
  · refine .inr (.inl ?_)
    ext d
    rcases candidates d with rfl | rfl <;> simp [hl, hr, distinct.symm]
  · refine .inr (.inr (.inl ?_))
    ext d
    rcases candidates d with rfl | rfl <;> simp [hl, hr, distinct]
  · apply Or.inl
    ext d
    rcases candidates d with rfl | rfl <;> simp [hl, hr]

end SHIGURE.Ariadne.RoundTrip
