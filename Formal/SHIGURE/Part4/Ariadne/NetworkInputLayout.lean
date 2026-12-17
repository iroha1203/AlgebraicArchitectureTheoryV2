import Formal.SHIGURE.Part4.Ariadne.NetworkInputData
import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # All four permission sets of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

/-- The common vertex and both parameter edges are fixed.
Neither of the two faces is part of the fixed subpresentation. -/
def fixed : Closed cells where
  vertices := Set.univ
  edges := {e | name e = .rx ∨ name e = .ry}
  faces := ∅
  triples := ∅
  edge _ _ := ⟨trivial, trivial⟩
  face _ h := h.elim
  triple _ h := h.elim

/-- Only the names b and c are subject to permission. -/
def design : Layout cells where
  P := fixed
  candidates := {e | name e = .b ∨ name e = .c}
  outside := by
    rintro e (h|h) (g|g) <;> cases h.symm.trans g

/-- All and only e and a are always allowed. -/
theorem always (e : Edge (SingleObj Name)) :
    e ∈ design.always ↔ name e = .e ∨ name e = .a := by
  change (¬ (name e = .rx ∨ name e = .ry)) ∧ (¬ (name e = .b ∨ name e = .c)) ↔ _
  cases name e <;> simp

/-- The first candidate belongs to both words. -/
def b : design.Candidate := ⟨loop .b, Or.inl rfl⟩

/-- The other candidate belongs only to the second word. -/
def c : design.Candidate := ⟨loop .c, Or.inr rfl⟩

/-- The two permissions vary independently. -/
theorem distinct : b ≠ c := by
  intro h
  cases (show Name.b = .c from congrArg (fun z : design.Candidate => name z.val) h)

/-- There are no additional candidate edges. -/
theorem candidates (d : design.Candidate) : d = b ∨ d = c := by
  have eq := (loop_name d.val).symm
  rcases d.property with h | h
  · exact Or.inl (Subtype.ext (eq.trans (congrArg loop h)))
  · exact Or.inr (Subtype.ext (eq.trans (congrArg loop h)))

/-- The four columns of the table exhaust every permission set. -/
theorem scopes (S : Set design.Candidate) :
    S = ∅ ∨ S = {b} ∨ S = {c} ∨ S = Set.univ := by
  by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
  · exact Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall (fun d => by
      rcases candidates d with rfl | rfl <;> assumption))))
  · right; left
    ext d
    rcases candidates d with rfl | rfl <;> simp [hb, hc, distinct.symm]
  · right; right; left
    ext d
    rcases candidates d with rfl | rfl <;> simp [hb, hc, distinct]
  · left
    ext d
    rcases candidates d with rfl | rfl <;> simp [hb, hc]

end SHIGURE.Ariadne.Network
