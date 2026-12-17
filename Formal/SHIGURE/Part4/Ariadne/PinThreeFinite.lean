import Formal.SHIGURE.Part4.Ariadne.PinThreeRegion

/-! # Finite presentations for the example of Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Three
open AffineTower Quiver
variable (E I : Type)

/-- All loop names occur in a finite enumeration when E is finite. -/
theorem finite_name [Finite E] : Finite (Name E) := by
  let f : Option (Option E) → Name E
    | none => .z
    | some none => .y
    | some (some i) => .extra i
  refine Finite.of_surjective f ?_
  rintro (_ | _ | i)
  · exact ⟨none, rfl⟩
  · exact ⟨some none, rfl⟩
  · exact ⟨some (some i), rfl⟩

/-- Only the isolated vertices are added to the shared vertex. -/
theorem finite_node [Finite I] : Finite (Node E I) := by
  let f : Option I → Node E I
    | none => .base
    | some i => .isolated i
  refine Finite.of_surjective f ?_
  rintro (_ | i)
  · exact ⟨none, rfl⟩
  · exact ⟨some i, rfl⟩

/-- Finiteness in the sense of Setting 11.1, including the extensions. -/
theorem finite_cells [Finite E] [Finite I] (b : Bool) : (cells E I b).IsFinite where
  vertices := finite_node E I
  edges := by
    letI := finite_name E
    exact Finite.of_surjective (loop E I) fun e => ⟨_, loop_name E I e⟩
  faces := inferInstanceAs (Finite Unit)
  triples := inferInstanceAs (Finite Empty)

/-- No face is inside the fixed part. -/
theorem fixed (b : Bool) : (layout E I b).P.Fixed (data E I b) := fun _ h => False.elim h

end SHIGURE.Ariadne.Pin.Three
