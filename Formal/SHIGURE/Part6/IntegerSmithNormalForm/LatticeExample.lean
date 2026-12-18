import Formal.SHIGURE.Part6.IntegerSmithNormalForm.AffineSystems

/-! # Testing the coset 1 + 2ℤ against a prescribed coordinate

The coordinate equations alone always have a solution. Membership in
the coset distinguishes the two targets.
-/

namespace SHIGURE.Smith.LatticeExample

open Matrix

/-- One generator, with a translated origin and an identity constraint. -/
def oddLine (d : ℤ) : System ℤ 1 1 1 :=
  ⟨fun _ => 1, Matrix.of fun _ _ => 2, 1, fun _ => d⟩

/-- Evaluate the parametrization before imposing the constraint. -/
theorem point (d : ℤ) (t : Fin 1 → ℤ) (i) :
    (oddLine d).point t i = 1 + 2 * t 0 := by
  change 1 + ((Matrix.of fun (_ _ : Fin 1) => (2 : ℤ)) *ᵥ t) i = _
  simp [Matrix.mulVec, dotProduct]

/-- The original point 3 is admitted, with parameter 1. -/
theorem three : (oddLine 3).Admits (fun _ => 3) := by
  refine ⟨⟨fun _ => 1, ?_⟩, Matrix.one_mulVec _⟩
  funext i
  rw [point]
  decide

/-- No choice of the parameter gives an admissible point for the target 4. -/
theorem four (x) : ¬ (oddLine 4).Admits x := by
  rintro ⟨⟨t, rfl⟩, h⟩
  change (1 : Mat ℤ 1 1) *ᵥ (oddLine 4).point t = (fun _ => 4) at h
  rw [Matrix.one_mulVec] at h
  have e : (oddLine 4).point t 0 = 4 := congrFun h 0
  rw [point] at e
  omega

/-- The lattice algorithm accepts 3 and rejects 4. -/
theorem solve :
    (oddLine 3).solve integerStrategy ≠ none ∧ (oddLine 4).solve integerStrategy = none := by
  simp only [ne_eq, System.integer_none_iff]
  exact ⟨fun h => h ⟨_, three⟩, fun ⟨x, hx⟩ => four x hx⟩

end SHIGURE.Smith.LatticeExample
