import Formal.SHIGURE.Part6.ObservationRevision.SmithQuotient

/-! # The kernel of the obstruction map in (19.6)

## Implementation notes

The residues and free coordinates vanish precisely under the tests
of (19.5). This gives an independent interpretation of both branches
of the solver, including the zero matrix and the empty codomain.
-/

namespace SHIGURE.Smith.Form
open Matrix
universe u
variable {R : Type u} [CommRing R] {m n : ℕ} {D : Arithmetic R} {A : Mat R m n}
  (f : Form D A)

/-- The cyclic coordinates record divisibility by all leading pivots. -/
theorem residues_zero (u : Fin m → R) :
    (f.project u).1 = 0 ↔
      ∀ i : Fin f.diag.rank, f.diag.entries i ∣ u (i.castLE f.diag.rows) := by
  rw [funext_iff]
  exact forall_congr' fun i => by
    rw [project_fst, Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton]

/-- The free coordinates record all zero-row tests. -/
theorem free_zero (u : Fin m → R) :
    (f.project u).2 = 0 ↔ ∀ i : Fin m, f.diag.rank ≤ i.val → u i = 0 := by
  rw [project_snd, funext_iff]
  constructor
  · intro h i hi
    let j : Fin (m - f.diag.rank) := ⟨i.val - f.diag.rank, by omega⟩
    have e : trailing f.diag.rows j = i := Fin.ext (Nat.add_sub_of_le hi)
    exact (congrArg u e.symm).trans (h j)
  · exact fun h i => h (trailing f.diag.rows i) (Nat.le_add_right _ _)

/-- Equation (19.5) is exactly vanishing of the obstruction class. -/
theorem obstruction_eq_zero (b : Fin m → R) : f.obstruction b = 0 ↔ f.Consistent b := by
  rw [obstruction_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    residues_zero, free_zero, consistent_iff]

/-- The kernel of the explicit projection after U is the original image. -/
theorem ker_obstruction [IsDomain R] :
    LinearMap.ker f.obstruction = LinearMap.range A.mulVecLin := by
  ext b
  rw [LinearMap.mem_ker, obstruction_eq_zero, ← f.exists_iff, LinearMap.mem_range]
  rfl

end SHIGURE.Smith.Form
