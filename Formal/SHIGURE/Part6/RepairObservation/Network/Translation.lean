import Formal.SHIGURE.Part6.RepairObservation.Network.AffinePath
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Occurrence expansion of affine transport in Constructions 21.1 and 21.27

## Implementation notes

A list retains repetitions. Recording the typed suffix with each occurrence
makes the product of all *later* linear maps available without arithmetic
on positions. Its final entry has the empty suffix.
-/

namespace SHIGURE.Ariadne.Network
open Quiver
universe u v w t
variable {V : Type w} [Quiver.{t} V] {x y z : V}

/-- Record the edge and the remaining path for each occurrence in travel order. -/
def occurrences {x : V} : ∀ {y : V}, Path x y → List (Σ e : Edge V, Path e.2.1 y)
  | _, .nil => []
  | _, @Path.cons _ _ _ y z w e =>
    (occurrences w).map (fun i => ⟨i.1, i.2.cons e⟩) ++ [⟨⟨y, z, e⟩, .nil⟩]

/-- The final edge extends every previous suffix and contributes once itself. -/
theorem occurrences_cons (w : Path x y) (e : y ⟶ z) :
    occurrences (w.cons e) =
      (occurrences w).map (fun i => ⟨i.1, i.2.cons e⟩) ++ [⟨⟨y, z, e⟩, .nil⟩] := rfl

/-- The list of summands includes exactly one entry per position in the word. -/
theorem occurrences_length (w : Path x y) : (occurrences w).length = w.length := by
  induction w with
  | nil => rfl
  | cons w e ih =>
    rw [occurrences_cons, List.length_append, List.length_map, ih, Path.length_cons]
    rfl

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  (M : Edge V → A ≃ₗ[R] A)

/-- The path translation in (21.2) and (21.18) is the sum of each
translation acted on by the product of all subsequent linear parts. -/
theorem translation_sum (w : Path x y) (t : Edge V → A) :
    translation M w t =
      ((occurrences w).map fun i => linearPart M i.2 (t i.1)).sum := by
  induction w with
  | nil => rfl
  | @cons y z w e ih =>
    rw [translation_cons, ih, map_list_sum, occurrences_cons, List.map_append,
      List.sum_append, List.map_map, List.map_map, List.map_singleton, List.sum_singleton]
    rfl

end SHIGURE.Ariadne.Network
