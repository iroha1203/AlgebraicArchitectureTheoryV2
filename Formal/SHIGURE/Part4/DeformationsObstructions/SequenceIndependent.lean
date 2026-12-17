import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceThree
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceClass
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceInvert

/-! # Independence of the pair of local protocol solutions -/

noncomputable section
namespace SHIGURE.Alternating


/-- All solutions on D(3) agree. -/
theorem second_unique (y : Lifts (away 3)) : y = second := by
  have e := three_zero (gap y second)
  exact Subtype.ext (sub_eq_zero.mp (show y.val - second.val = 0 from congrArg Subtype.val e))

/-- The comparison (13.5) uses the very same coefficient restrictions. -/
theorem initial_map (g : Group (away 2)) :
    six (linear fromTwo g) = fromTwo (dyadic g) := rfl

/-- Changing either local solution preserves the specified quotient class. -/
theorem independent (x : Lifts (away 2)) (y : Lifts (away 3)) :
    project (six (gap (restrict fromThree y) (restrict fromTwo x))) = marked := by
  rw [second_unique y]
  change project (fromThree (second.val 0) - fromTwo (x.val 0)) =
    project (fromThree (second.val 0) - fromTwo (first.val 0))
  have he (z : away 2) : project (fromTwo z) = 0 := (project_zero _).mpr ⟨z,rfl⟩
  rw [map_sub,map_sub,he,he]

/-- No pair agrees on the intersection. -/
theorem distinct (x : Lifts (away 2)) (y : Lifts (away 3)) :
    restrict fromThree y ≠ restrict fromTwo x := by
  intro e
  have z : gap (restrict fromThree y) (restrict fromTwo x) = 0 := by
    rw [e]
    exact Subtype.ext (sub_self _)
  apply nonzero
  rw [← independent x y,z,map_zero,map_zero]

end SHIGURE.Alternating

namespace SHIGURE.Alternating

/-- An integral solution would supply a compatible pair on the two opens. -/
theorem no_integral : IsEmpty (Lifts ℤ) := by
  refine ⟨fun x => distinct (restrict (Int.castRingHom _) x)
    (restrict (Int.castRingHom _) x) ?_⟩
  apply Subtype.ext
  funext n
  change fromThree (x.val n) = fromTwo (x.val n)
  rw [map_intCast,map_intCast]

end SHIGURE.Alternating
