import Formal.SHIGURE.Part7.LocalReconstruction.BusyCoefficients

/-! # The entire Busy carrier recovered from the ledger graphs

## Implementation notes

Example 22.6(1) uses the phase records of Theorem 22.2a(3). Start with just
the ambient graphs and the actual membership tests, then ask whether the
four restricted graphs exist. The universal update test determines precisely
which raw records occur. On the unit locus the projection of a Busy solution
to its three coordinates is bijective over every algebra. We also compute
the recorded restriction of finish on each of those triples.
-/

universe u

namespace SHIGURE.Reconstruction.Phase

open ConstrainedChanges.PhaseLedger

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The evaluation condition tests the named coefficients on the record itself. -/
abbrev Evaluated (R : Type u) [CommRing R] :=
  {W : Record R // IsUnit (W.raw.slots.value 0) ∧ IsUnit (W.raw.slots.value 1)}

/-- The repaired integer ledger supplies a full record. Keeping the original
coefficient with the same two units fails even for a single application. -/
theorem integer_repair :
    (∃ W : Record ℤ, W.raw = Raw.read ⟨1, 1, 1⟩) ∧
    ¬ ∃ W : Record ℤ, W.raw = Raw.read (oldParameters ℤ 1 1) := by
  constructor
  · let c : Candidate ℤ := ⟨⟨1, 1, 1⟩, (factors_iff_words _).mp (repaired_accepted 1 1)⟩
    exact ⟨Record.read c, rfl⟩
  · rintro ⟨W, h⟩
    apply old_rejected
    have e := (factors_iff_words _).mpr W.assemble.property
    change ∃ G : Equation.Graph (withInput (parameters W.raw.slots))
      (state (parameters W.raw.slots)), G.Factors (update (parameters W.raw.slots)) at e
    rw [h, Raw.parameters_read] at e
    exact e

/-- Existence of all four restricted graphs, including the actual finish graph,
is equivalent to a single equation in the three observed parameters. -/
theorem Raw.completable (V : Raw R) :
    (∃! W : Record R, W.raw = V) ↔
      V.slots.value 1 * V.slots.value 0 * (1 - V.slots.value 2) = 0 := by
  change _ ↔ (parameters V.slots).mu * (parameters V.slots).delta *
    (1 - (parameters V.slots).rho) = 0
  rw [← factors_iff, factors_iff_words]
  constructor
  · rintro ⟨W, rfl, _⟩
    exact W.assemble.property
  · intro h
    refine ⟨Record.read ⟨parameters V.slots, h⟩, V.read_parameters, ?_⟩
    intro W e
    exact Record.ext (e.trans V.read_parameters.symm)

/-- The primitive membership test is exactly preservation of the sum under finish. -/
theorem Raw.member_iff (V : Raw R) (A : CommAlgCat.{u} R) (x : Fin 3 → A) :
    V.membership.value ⟨A, x⟩ ↔
      V.idleRead.app A (V.stop.app A x) 0 = V.busyRead.app A x 0 := by
  rw [V.law_iff, V.idleRead_eq, V.stop_eq, V.busyRead_eq, release_observation_iff,
    holds_state_iff]

namespace Evaluated

/-- The third coefficient is uniquely determined under the two unit tests. -/
theorem rho (W : Evaluated R) : W.val.raw.slots.value 2 = 1 :=
  W.val.unit_coefficient W.property.1 W.property.2

/-- The observed parameter tuple is exactly the repaired family of Example 8.15. -/
theorem repaired (W : Evaluated R) :
    parameters W.val.raw.slots = ⟨W.val.raw.slots.value 0, W.val.raw.slots.value 1, 1⟩ :=
  Parameters.ext rfl rfl W.rho

/-- Every triple really is accepted by the membership table over each test algebra. -/
theorem accepts (W : Evaluated R) (A : CommAlgCat.{u} R) (x : Fin 3 → A) :
    W.val.raw.membership.value ⟨A, x⟩ :=
  (W.val.raw.law_iff A x).mpr ((holds_state_iff _ x).mp
    (full_carrier (parameters W.val.raw.slots) W.property.1 W.property.2 W.val.factor x))

/-- The projection of the recovered solution space is bijective onto the full
affine three-space over every test algebra, including the base ring itself. -/
def coordinates (W : Evaluated R) (A : CommAlgCat.{u} R) :
    W.val.raw.domain.presentation.Point A ≃ (Fin 3 → A) where
  toFun := Subtype.val
  invFun x := ⟨x, full_carrier (parameters W.val.raw.slots)
    W.property.1 W.property.2 W.val.factor x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The original Part 3 Busy subtype likewise has every ambient state. -/
def carrier (W : Evaluated R) : Busy R W.val.assemble.val ≃ AmbientBusy R where
  toFun := Subtype.val
  invFun x := ⟨x, by
    change law R (parameters W.val.raw.slots) x = 0
    rw [W.repaired]
    exact repaired_law R _ _ x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Read finish in its actual solution graph, at an arbitrary admitted triple.
The two operands in the second component include the retained snapshot. -/
theorem stop (W : Evaluated R) (A : CommAlgCat.{u} R) (x : Fin 3 → A) :
    pair (W.val.stop.app A ((W.coordinates A).symm x)).val =
      (x 0 + algebraMap R A (W.val.raw.slots.value 1) * x 2,
        x 1 - algebraMap R A (W.val.raw.slots.value 1) * x 2) := by
  rw [← W.val.stop_factor, W.val.raw.stop_eq]
  change pair ((release (parameters W.val.raw.slots)).app A x) = _
  have e : Parameters.map R (algebraMap R A) (parameters W.val.raw.slots) =
      ⟨algebraMap R A (W.val.raw.slots.value 0),
        algebraMap R A (W.val.raw.slots.value 1), 1⟩ :=
    Parameters.ext rfl rfl ((congrArg (algebraMap R A) W.rho).trans (map_one _))
  rw [release_apply, e]
  exact repaired_finish A _ _ (triple x)

/-- Construct the whole recorded operation family at any two units. -/
def ofUnits (z : Rˣ × Rˣ) : Evaluated R :=
  ⟨Record.read ⟨⟨z.1, z.2, 1⟩, (factors_iff_words _).mp (repaired_accepted (R := R) z.1 z.2)⟩,
    z.1.isUnit, z.2.isUnit⟩

/-- No parameter pairs are lost, even over a ring with zero divisors. -/
def units : Rˣ × Rˣ ≃ Evaluated R where
  toFun := ofUnits
  invFun W := (W.property.1.unit, W.property.2.unit)
  left_inv _ := Prod.ext (Units.ext rfl) (Units.ext rfl)
  right_inv W := by
    apply Subtype.ext
    apply Record.ext
    refine Eq.trans ?_ W.val.raw.read_parameters
    exact congrArg Raw.read W.repaired.symm

/-- Restriction along any coefficient map preserves the two evaluation tests. -/
def change (W : Evaluated R) (φ : R →+* S) : Evaluated S :=
  ⟨W.val.change φ, by
    rw [Record.change_slot, Record.change_slot]
    exact ⟨W.property.1.map φ, W.property.2.map φ⟩⟩

/-- The recovered unit parameters transform by the original homomorphism. -/
theorem units_change (W : Evaluated R) (φ : R →+* S) :
    units.symm (W.change φ) =
      ((Units.map φ.toMonoidHom) (units.symm W).1, (Units.map φ.toMonoidHom) (units.symm W).2) :=
  Prod.ext (Units.ext (W.val.change_slot φ 0)) (Units.ext (W.val.change_slot φ 1))

end Evaluated

end

end SHIGURE.Reconstruction.Phase
