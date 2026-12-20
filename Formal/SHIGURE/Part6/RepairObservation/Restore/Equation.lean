import Formal.SHIGURE.Part6.RepairObservation.Linear.Evaluation
import Formal.SHIGURE.Part6.RepairObservation.Linear.Output
import Formal.SHIGURE.Part6.RepairObservation.Restore.Coordinates

/-! # All solutions and both output tags in finite coordinates

Proposition 21.9, from the equation supplied to elimination back to (21.1).

## Implementation notes

The matrix equation is itself a `Correction`, in exactly the representation
used by the computations on finite rows. A bijection on each *entire*
solution fiber keeps all degrees of freedom, even when a particular solver
returns only one solution. Mapping the inverse chart over an option also
keeps the failure symbol distinct from a zero correction.
-/

namespace SHIGURE.Correction
open Matrix

variable {k X H Y : Type*} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  {n d t : ℕ} (E : Correction k X H Y) (a : X ≃ₗ[k] (Fin n → k))
  (b : H ≃ₗ[k] (Fin d → k)) (c : Y ≃ₗ[k] (Fin t → k))

/-- Compute the two matrices and the constant term of (21.1) in the
specified finite coordinates. -/
def inCoordinates : Correction k (Fin n → k) (Fin d → k) (Fin t → k) :=
  ⟨(coordinateMatrix b c E.D).mulVecLin, (coordinateMatrix a c E.B).mulVecLin, c E.b⟩

/-- The matrix for the differential decodes the full correction. -/
theorem inCoordinates_D (x : Fin d → k) :
    (E.inCoordinates a b c).D x = c (E.D (b.symm x)) :=
  coordinateMatrix_mulVec b c E.D x

/-- The same statement for the linear input operator. -/
theorem inCoordinates_B (x : Fin n → k) :
    (E.inCoordinates a b c).B x = c (E.B (a.symm x)) :=
  coordinateMatrix_mulVec a c E.B x

/-- The constant term and input variation recover the signed right hand
side of the actual input. -/
theorem inCoordinates_rhs (v : X) :
    (E.inCoordinates a b c).rhs (a v) = c (E.rhs v) := by
  rw [rhs_apply, E.inCoordinates_B, a.symm_apply_apply, E.rhs_apply, map_add]
  rfl

/-- A solution is tested by exactly the original equation on decoding. -/
theorem equation_inCoordinates_iff (v : X) (x : Fin d → k) :
    (E.inCoordinates a b c).D x = (E.inCoordinates a b c).rhs (a v) ↔
      E.D (b.symm x) = E.rhs v := by
  rw [E.inCoordinates_D, E.inCoordinates_rhs, c.injective.eq_iff]

/-- Proposition 21.9. The matrix describes all corrections at the given
input, with inverse given by the forward chart of the correction module. -/
def coordinateSolutions (v : X) :
    {x // (E.inCoordinates a b c).D x = (E.inCoordinates a b c).rhs (a v)} ≃
      {h // E.D h = E.rhs v} :=
  b.symm.toEquiv.subtypeEquiv (E.equation_inCoordinates_iff a b c v)

/-- The bijection decodes the supplied vector. -/
theorem coordinateSolutions_val (v : X) (x) :
    (E.coordinateSolutions a b c v x).val = b.symm x.val := rfl

/-- Every original solution encodes to the specified coordinates. -/
theorem coordinateSolutions_symm_val (v : X) (h) :
    ((E.coordinateSolutions a b c v).symm h).val = b h.val := rfl

/-- The matrix solvability test includes the case of an empty solution fiber. -/
theorem solvable_inCoordinates_iff (v : X) :
    (E.inCoordinates a b c).Solvable (a v) ↔ E.Solvable v := by
  exact (nonempty_subtype.symm.trans (E.coordinateSolutions a b c v).nonempty_congr).trans
    nonempty_subtype

/-- Equation (21.4) transports both ways, including impossibility. -/
theorem valid_inCoordinates_iff (v : X) (z : Option (Fin d → k)) :
    (E.inCoordinates a b c).Valid (a v) z ↔ E.Valid v (z.map b.symm) := by
  cases z with
  | none => exact (E.solvable_inCoordinates_iff a b c v).not
  | some x => exact E.equation_inCoordinates_iff a b c v x

/-- Use a vector returned by the solver in the input chart without
separately specifying the decoded input. -/
theorem valid_decode_iff (x : Fin n → k) (z : Option (Fin d → k)) :
    (E.inCoordinates a b c).Valid x z ↔ E.Valid (a.symm x) (z.map b.symm) := by
  rw [← E.valid_inCoordinates_iff a b c, a.apply_symm_apply]

/-- A decision on the finite equation has exactly its original meaning. -/
theorem decision_inCoordinates_iff (v : X) (z : Bool) :
    (E.inCoordinates a b c).Decision (a v) z ↔ E.Decision v z :=
  iff_congr Iff.rfl (E.solvable_inCoordinates_iff a b c v)

/-- The decision kernel test of (21.5) uses the same correction image
after encoding an arbitrary input displacement. -/
theorem direction_inCoordinates_iff (u : X) :
    (E.inCoordinates a b c).direction (a u) = 0 ↔ E.direction u = 0 := by
  rw [direction_eq_zero, direction_eq_zero, LinearMap.mem_range, LinearMap.mem_range]
  rw [b.symm.surjective.exists]
  exact exists_congr fun x => by
    rw [E.inCoordinates_D, E.inCoordinates_B, a.symm_apply_apply, c.injective.eq_iff]

/-- The numerical kernel test sees the same displacements in either chart. -/
theorem input_inCoordinates_iff (u : X) :
    (E.inCoordinates a b c).B (a u) = 0 ↔ E.B u = 0 := by
  rw [E.inCoordinates_B, a.symm_apply_apply, map_eq_zero_iff _ c.injective]

/-- A row computed from the elimination table gives a dual impossibility
certificate on the original relative face module. -/
theorem dual_inCoordinates (v : X) (ψ : (Fin t → k) →ₗ[k] k)
    (hz : ψ.comp (E.inCoordinates a b c).D = 0)
    (hn : ψ ((E.inCoordinates a b c).rhs (a v)) ≠ 0) :
    (ψ.comp c.toLinearMap).comp E.D = 0 ∧ (ψ.comp c.toLinearMap) (E.rhs v) ≠ 0 := by
  rw [E.inCoordinates_rhs] at hn
  exact ⟨(coordinateMatrix_kills b c E.D ψ).mp hz, hn⟩

end SHIGURE.Correction
