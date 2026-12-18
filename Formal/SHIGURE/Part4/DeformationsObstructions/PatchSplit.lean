import Formal.SHIGURE.Part4.DeformationsObstructions.PatchPoint

/-! # Free and dependent coordinates of Theorem 12.21

## Implementation notes

The equivalence orders dependent variables first, matching the columns
of the chosen determinant. Keeping its complement as a separate type
also treats the case of no free variables.
-/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
variable {V U : Type v} {n : ℕ} {R : Type w} (e : (Fin n ⊕ U) ≃ V)

/-- The freely specified coordinates. -/
def free (e : (Fin n ⊕ U) ≃ V) (x : V → R) := fun i => x (e (.inr i))

/-- The coordinates solved for by the invertible minor. -/
def dependent (e : (Fin n ⊕ U) ≃ V) (x : V → R) := fun i => x (e (.inl i))

/-- Assemble all coordinates in the original order. -/
def assemble (e : (Fin n ⊕ U) ≃ V) (t : U → R) (z : Fin n → R) : V → R :=
  Sum.elim z t ∘ e.symm

/-- Free coordinates of an assembled tuple. -/
theorem free_assemble (t : U → R) (z : Fin n → R) :
    free e (assemble e t z) = t := by
  funext i
  simp [free,assemble]

/-- Dependent coordinates of an assembled tuple. -/
theorem dependent_assemble (t : U → R) (z : Fin n → R) :
    dependent e (assemble e t z) = z := by
  funext i
  simp [dependent,assemble]

/-- Recover the entire tuple. -/
theorem assemble_parts (x : V → R) :
    assemble e (free e x) (dependent e x) = x := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [free,dependent,assemble]

end SHIGURE.SmoothPatch
