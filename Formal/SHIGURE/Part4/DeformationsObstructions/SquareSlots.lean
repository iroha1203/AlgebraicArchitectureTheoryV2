import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateData
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareTriple

/-! # Coordinates for the nonempty intersections in Section 12.4

## Implementation notes

Use only the four nonempty pairs as coordinates, keeping their increasing
Čech order. Keeping all six pairs as unrestricted residues would assign
spurious values to the two empty intersections. Using the cycle order
instead would reverse the sign of the last pair in the differential.
-/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

/-- The four nonzero positions of an ordered one-cochain, in the order
01, 12, 23, 03. The last pair is written in increasing order. -/
def position : Fin 4 → Simplex (Fin 4) 1
  | 0 => p01
  | 1 => p12
  | 2 => p23
  | 3 => p03

/-- Coordinate of a pair in the displayed list. Unused on the diagonals. -/
def slot (s : Simplex (Fin 4) 1) : Fin 4 :=
  if s 1 = s 0 + 1 then s 0 else 3

/-- The displayed positions are distinct. -/
theorem slot_position : ∀ i : Fin 4, slot (position i) = i := by decide

/-- Every unlisted pair has empty intersection. -/
theorem listed (s : Simplex (Fin 4) 1) :
    position (slot s) = s ∨ (overlap U s).val = ∅ := by
  rcases all_pairs s with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr empty02
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr empty13
  · exact Or.inl rfl

/-- Each listed pair meets at the end of edge i. -/
theorem at_end (i : Fin 4) : (overlap U (position i)).val = {Sum.inl (i+1)} := by
  rcases (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide) i with
    rfl | rfl | rfl | rfl
  · exact meet01
  · exact meet12
  · exact meet23
  · exact meet03

/-- The actual common vertex. -/
def shared (i : Fin 4) : Point (overlap U (position i)).val :=
  ⟨i+1,by rw [at_end]; rfl⟩

end SHIGURE.Rotation.Square
