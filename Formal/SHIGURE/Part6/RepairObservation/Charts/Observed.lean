import Formal.SHIGURE.Part6.RepairObservation.Charts.Reference

/-! # Representatives of consistent observations

## Implementation notes

The consistency equations are the entries of a linear residual on stacked
right hand sides. Their specialization at fixed known data gives the equations
in the response variables. The representative itself is defined by a matrix
formula before testing consistency, so evaluation commutes with base change.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Matrix

namespace Pivot

variable {R : Type*} [CommRing R] {I : Type*} {N : Type*} [Fintype N] [DecidableEq N]
  {r : ℕ} (p : Pivot I N r) (A : Matrix I N R)

/-- The regular formula for zero free variables is linear in its right hand side. -/
def sectionMap : (I → R) →ₗ[R] (N → R) where
  toFun := p.solve A
  map_add' x y := by
    have e : (x + y) ∘ p.row = x ∘ p.row + y ∘ p.row := rfl
    rw [solve, solve, solve, e, mulVec_add, mulVec_add]
  map_smul' a x := by
    have e : (a • x) ∘ p.row = a • (x ∘ p.row) := rfl
    rw [solve, solve, e, mulVec_smul, mulVec_smul]
    rfl

/-- The entries of this linear map cut out the consistency locus. -/
def residual : (I → R) →ₗ[R] (I → R) :=
  LinearMap.id - A.mulVecLin.comp (p.sectionMap A)

/-- Linear equations of the image in Proposition 21.13, valid over the
chart ring and after any further specialization. -/
theorem residual_zero_iff (h : p.Valid A) (b : I → R) :
    p.residual A b = 0 ↔ ∃ x, A *ᵥ x = b := by
  change b - A *ᵥ p.solve A b = 0 ↔ _
  rw [sub_eq_zero, eq_comm, p.solve_iff A h]

end Pivot

namespace Equations.Pivots

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {E : Equations R I N P H J} {t : PrimeSpectrum R}
  [Fintype N] [Fintype H] (p : E.Pivots t) (φ : R →+* S)

/-- A selected observation minor stays invertible and the higher equations
hold on every realization of the common chart. -/
theorem observation_chart (h : Realizes p.conditions t φ) :
    p.observation.Valid (E.map φ).Q := by
  rw [← map_Q]
  exact (pivot_iff p.observation_valid).mp h.right.right.left

variable [DecidableEq N]

/-- The regular expression for the representative v_y of Proposition 21.13. -/
def representative (y : J → S) : N → S :=
  p.observation.solve (E.map φ).Q (Sum.elim (E.map φ).s y)

/-- Consistency of responses is defined by the lower equations of the
regular reduction, applied to the stacked right hand side (s,y). -/
theorem consistent_iff (h : Realizes p.conditions t φ) (y : J → S) :
    p.observation.residual (E.map φ).Q (Sum.elim (E.map φ).s y) = 0 ↔
      ∃ v, (E.map φ).L *ᵥ v = (E.map φ).s ∧ (E.map φ).O *ᵥ v = y := by
  rw [Pivot.residual_zero_iff _ _ (p.observation_chart φ h)]
  exact exists_congr fun v => (E.map φ).Q_eq v y

/-- At every consistent response, the computed representative satisfies
both the known equations and the responses. -/
theorem representative_spec (h : Realizes p.conditions t φ) (y : J → S)
    (ok : ∃ v, (E.map φ).L *ᵥ v = (E.map φ).s ∧ (E.map φ).O *ᵥ v = y) :
    (E.map φ).L *ᵥ p.representative φ y = (E.map φ).s ∧
      (E.map φ).O *ᵥ p.representative φ y = y := by
  obtain ⟨v, hv⟩ := ok
  apply ((E.map φ).Q_eq _ y).mp
  exact (p.observation.solve_iff _ (p.observation_chart φ h) _).mpr
    ⟨v, ((E.map φ).Q_eq v y).mpr hv⟩

/-- The representative specializes with both the structural parameters
and the response y. -/
theorem map_representative (h : Realizes p.conditions t φ) (y : J → S)
    {T : Type*} [CommRing T] (ψ : S →+* T) :
    ψ ∘ p.representative φ y = p.representative (ψ.comp φ) (ψ ∘ y) := by
  have e : ψ ∘ Sum.elim (E.map φ).s y = Sum.elim (E.map (ψ.comp φ)).s (ψ ∘ y) := by
    funext i
    cases i <;> rfl
  rw [representative, Pivot.map_solve _ _ (p.observation_chart φ h), e, map_Q, map_map]
  rfl

end Equations.Pivots

end SHIGURE.RepairCharts
