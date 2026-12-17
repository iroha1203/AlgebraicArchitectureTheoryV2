import Formal.SHIGURE.Part4.DeformationsObstructions.SquareData

/-! # The six ordered pairs in the directed cycle -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

/-- Strictly ordered pair of edges 0 and 1. -/
def p01 : Simplex (Fin 4) 1 := pair (show (0 : Fin 4) < 1 by decide)

/-- The first diagonal. -/
def p02 : Simplex (Fin 4) 1 := pair (show (0 : Fin 4) < 2 by decide)

/-- The closing pair in increasing index order. -/
def p03 : Simplex (Fin 4) 1 := pair (show (0 : Fin 4) < 3 by decide)

/-- Edges 1 and 2. -/
def p12 : Simplex (Fin 4) 1 := pair (show (1 : Fin 4) < 2 by decide)

/-- The second diagonal. -/
def p13 : Simplex (Fin 4) 1 := pair (show (1 : Fin 4) < 3 by decide)

/-- Edges 2 and 3. -/
def p23 : Simplex (Fin 4) 1 := pair (show (2 : Fin 4) < 3 by decide)

/-- An ordered pair is determined by its two entries. -/
theorem pair_ext {s t : Simplex (Fin 4) 1} (a : s 0 = t 0) (b : s 1 = t 1) : s = t := by
  ext i : 1
  rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) i with rfl | rfl
  · exact a
  · exact b

/-- The six ordered pairs account for every component of a 1-cochain. -/
theorem all_pairs (s : Simplex (Fin 4) 1) :
    s = p01 ∨ s = p02 ∨ s = p03 ∨ s = p12 ∨ s = p13 ∨ s = p23 := by
  have h := s.strictMono (show (0 : Fin 2) < 1 by decide)
  have hs : (s 0 = 0 ∧ s 1 = 1) ∨ (s 0 = 0 ∧ s 1 = 2) ∨ (s 0 = 0 ∧ s 1 = 3) ∨
      (s 0 = 1 ∧ s 1 = 2) ∨ (s 0 = 1 ∧ s 1 = 3) ∨ (s 0 = 2 ∧ s 1 = 3) := by omega
  exact hs.imp (fun ⟨a,b⟩ => pair_ext a b) (fun h' =>
    h'.imp (fun ⟨a,b⟩ => pair_ext a b) (fun h'' =>
    h''.imp (fun ⟨a,b⟩ => pair_ext a b) (fun h''' =>
    h'''.imp (fun ⟨a,b⟩ => pair_ext a b) (fun h4 =>
    h4.imp (fun ⟨a,b⟩ => pair_ext a b) (fun ⟨a,b⟩ => pair_ext a b)))))

end SHIGURE.Rotation.Square
