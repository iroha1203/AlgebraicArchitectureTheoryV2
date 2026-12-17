import Formal.SHIGURE.Part4.Ariadne.PinThreeRegion

/-! # Computing both words in the example of Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Three
open AffineTower Quiver
variable (E I : Type)

variable (b allow : Bool) (v : Edge (Node E I) → F)

/-- Evaluating the actual left operation at any point gives z plus that point. -/
theorem left_apply (f : (cells E I b).F) (a : F) :
    (shift F (0 : F) * word (applyValue (unit E I) v) ((cells E I b).left f)) a =
      v (loop E I .z) + a :=
  zero_add _

/-- The right operation includes each occurrence of y exactly once. -/
theorem right_apply (f : (cells E I b).F) (a : F) :
    word (applyValue (unit E I) v) ((cells E I b).right f) a =
      mul b (v (loop E I .y)) + a := by
  cases b
  · rfl
  · exact (add_assoc (v (loop E I .y)) (v (loop E I .y)) a).symm

/-- Proposition 11.10. These conditions characterize actual repairs,
including the case when the sole candidate must vanish. -/
theorem mem_read :
    v ∈ Set.range (read E I b allow) ↔
      v (loop E I .z) = mul b (v (loop E I .y)) ∧ (allow = false → v (loop E I .y) = 0) := by
  refine (mem_value_iff (layout E I b) (unit E I) (unit E I) (fun _ => 0) v
    (align E I b) (S := scope E I b allow)).trans ?_
  constructor
  · rintro ⟨h, _, ha⟩
    have h0 := congrArg (fun g : F ≃ᵃ[F] F => g 0) (h ())
    exact ⟨add_right_cancel ((left_apply E I b v () 0).symm.trans
      (h0.trans (right_apply E I b v () 0))),
      fun hn => ha ⟨loop E I .y, rfl⟩ (by change allow ≠ true; rw [hn]; decide)⟩
  · rintro ⟨hz, hy⟩
    refine ⟨fun f => AffineEquiv.ext fun a => ?_, fun _ h => False.elim h, ?_⟩
    · rw [left_apply, right_apply, hz]
    · intro e he
      have hn : allow ≠ true := he
      rw [show e.val = loop E I .y from e.property]
      exact hy (Bool.eq_false_iff.mpr hn)

end SHIGURE.Ariadne.Pin.Three
