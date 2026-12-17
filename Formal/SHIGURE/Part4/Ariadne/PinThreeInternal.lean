import Formal.SHIGURE.Part4.Ariadne.PinThreeImage

/-! # Internal disagreement despite shared equality in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Three
open AffineTower Quiver
variable (E I : Type)

/-- For any permitted repair the shared value determines y.
This does not determine the coordinates of the extra loops. -/
theorem solve_y (b allow : Bool) (q : Obj E I b allow) :
    read E I b allow q (loop E I .y) = mul b (read E I b allow q (loop E I .z)) := by
  have h := ((mem_read E I b allow _).mp ⟨q, rfl⟩).1
  rw [h, involution]

/-- Proposition 11.10. At shared value one, the first region
requires y = 1 while the second requires y = 2. -/
theorem different :
    ∃ p : Obj E I false true, ∃ q : Obj E I true true,
      ((project E I false true).obj p).value = ((project E I true true).obj q).value ∧
      read E I false true p (loop E I .z) = 1 ∧
      read E I false true p (loop E I .y) = 1 ∧
      read E I true true q (loop E I .y) = 2 ∧
      read E I false true p (loop E I .y) ≠ read E I true true q (loop E I .y) := by
  have hz : true = false → (1 : F) = 0 := fun h => (Bool.false_ne_true h.symm).elim
  obtain ⟨p, hp⟩ := (shared_iff E I false true 1).mpr hz
  obtain ⟨q, hq⟩ := (shared_iff E I true true 1).mpr hz
  refine ⟨p, q, ?_, hp, ?_⟩
  · rw [project_value, project_value, hp, hq]
  · rw [solve_y, solve_y E I true, hp, hq]
    decide

end SHIGURE.Ariadne.Pin.Three
