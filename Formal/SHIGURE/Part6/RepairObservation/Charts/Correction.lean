import Formal.SHIGURE.Part6.RepairObservation.Charts.Factor

/-! # Common numerical corrections under the rank test

## Implementation notes

The formula for the correction is regular on the chart. Its validity locus
is the zero locus of the residual of the differential on the reconstructed
right hand side. It can be tested by equality over a residue field. The
factorization of B proved from the minors makes a single such result valid
for every input with the queried values.
-/

noncomputable section

namespace SHIGURE.RepairCharts.Equations.Pivots

open Matrix

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {E : Equations R I N P H J} {t : PrimeSpectrum R}
  [Fintype N] [Fintype H] (p : E.Pivots t) (φ : R →+* S)

/-- The selected differential minor and its equations remain valid on
the chart. -/
theorem differential_chart (h : Realizes p.conditions t φ) :
    p.correctionBlock.Valid (E.map φ).D :=
  (pivot_iff p.correction_valid).mp h.right.left.right

variable [DecidableEq N]

/-- The right hand side b₀ + B v_y, evaluated at the regular representative. -/
def rhs (y : J → S) : P → S := (E.map φ).b + (E.map φ).B *ᵥ p.representative φ y

/-- Specializing parameters and responses specializes the reconstructed
right hand side. -/
theorem map_rhs (h : Realizes p.conditions t φ) (y : J → S)
    {T : Type*} [CommRing T] (ψ : S →+* T) :
    ψ ∘ p.rhs φ y = p.rhs (ψ.comp φ) (ψ ∘ y) := by
  funext i
  rw [Function.comp_apply, rhs, Pi.add_apply, map_add, ψ.map_mulVec,
    p.map_representative φ h y ψ]
  rfl

variable [DecidableEq H]

/-- The regular correction h_y of Proposition 21.13. Its entries use
only the selected minors for the representative and the differential. -/
def correction (y : J → S) : H → S :=
  p.correctionBlock.solve (E.map φ).D (p.rhs φ y)

/-- The computed correction solves its right hand side whenever that
right hand side belongs to the image. -/
theorem correction_iff (h : Realizes p.conditions t φ) (y : J → S) :
    (E.map φ).D *ᵥ p.correction φ y = p.rhs φ y ↔
      ∃ d, (E.map φ).D *ᵥ d = p.rhs φ y :=
  p.correctionBlock.solve_iff _ (p.differential_chart φ h) _

/-- The correction commutes with changes of coefficients and responses. -/
theorem map_correction (h : Realizes p.conditions t φ) (y : J → S)
    {T : Type*} [CommRing T] (ψ : S →+* T) :
    ψ ∘ p.correction φ y = p.correction (ψ.comp φ) (ψ ∘ y) := by
  rw [correction, Pivot.map_solve _ _ (p.differential_chart φ h), p.map_rhs φ h y ψ]
  rfl

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq H] in
/-- Factorization on the chart identifies the reconstructed right hand
side with the actual right hand side of every input having that response. -/
theorem rhs_eq (h : Realizes p.conditions t φ)
    (num : ∀ w, (E.atPoint t).L *ᵥ w = 0 → (E.atPoint t).O *ᵥ w = 0 →
      (E.atPoint t).B *ᵥ w = 0)
    (y : J → S) (v : N → S) (hv : (E.map φ).L *ᵥ v = (E.map φ).s)
    (hy : (E.map φ).O *ᵥ v = y) :
    p.rhs φ y = (E.map φ).b + (E.map φ).B *ᵥ v := by
  have e := p.representative_spec φ h y ⟨v, hv, hy⟩
  rw [rhs, p.read_B φ h num y _ e.1 e.2, p.read_B φ h num y v hv hy]

/-- Proposition 21.13, when the numerical kernel test holds the computed
correction works simultaneously for every input yielding the same responses. -/
theorem common_iff (h : Realizes p.conditions t φ)
    (num : ∀ w, (E.atPoint t).L *ᵥ w = 0 → (E.atPoint t).O *ᵥ w = 0 →
      (E.atPoint t).B *ᵥ w = 0)
    (y : J → S) (v : N → S) (hv : (E.map φ).L *ᵥ v = (E.map φ).s)
    (hy : (E.map φ).O *ᵥ v = y) :
    (E.map φ).D *ᵥ p.correction φ y = (E.map φ).b + (E.map φ).B *ᵥ v ↔
      ∃ d, (E.map φ).D *ᵥ d = (E.map φ).b + (E.map φ).B *ᵥ v := by
  rw [← p.rhs_eq φ h num y v hv hy, p.correction_iff φ h]

/-- The entries cutting out the solvable right hand sides are linear
residual equations on the chart and compute the same test at each input. -/
theorem residual_iff (h : Realizes p.conditions t φ)
    (num : ∀ w, (E.atPoint t).L *ᵥ w = 0 → (E.atPoint t).O *ᵥ w = 0 →
      (E.atPoint t).B *ᵥ w = 0)
    (y : J → S) (v : N → S) (hv : (E.map φ).L *ᵥ v = (E.map φ).s)
    (hy : (E.map φ).O *ᵥ v = y) :
    p.correctionBlock.residual (E.map φ).D (p.rhs φ y) = 0 ↔
      ∃ d, (E.map φ).D *ᵥ d = (E.map φ).b + (E.map φ).B *ᵥ v := by
  rw [Pivot.residual_zero_iff _ _ (p.differential_chart φ h), p.rhs_eq φ h num y v hv hy]

variable [Fintype P]

/-- At residue fields with a supplied equality test, return the regular
correction on its consistency locus and report failure off that locus. -/
def output [DecidableEq S] (y : J → S) : Option (H → S) :=
  if p.correctionBlock.residual (E.map φ).D (p.rhs φ y) = 0 then some (p.correction φ y)
  else none

/-- The entire response fiber has the same successful correction or the
same impossibility result. No equality test on the unknown inputs is used. -/
theorem output_spec [DecidableEq S] (h : Realizes p.conditions t φ)
    (num : ∀ w, (E.atPoint t).L *ᵥ w = 0 → (E.atPoint t).O *ᵥ w = 0 →
      (E.atPoint t).B *ᵥ w = 0)
    (y : J → S) (v : N → S) (hv : (E.map φ).L *ᵥ v = (E.map φ).s)
    (hy : (E.map φ).O *ᵥ v = y) :
    match p.output φ y with
    | some d => (E.map φ).D *ᵥ d = (E.map φ).b + (E.map φ).B *ᵥ v
    | none => ¬ ∃ d, (E.map φ).D *ᵥ d = (E.map φ).b + (E.map φ).B *ᵥ v := by
  unfold output
  by_cases he : p.correctionBlock.residual (E.map φ).D (p.rhs φ y) = 0
  · rw [if_pos he]
    exact (p.common_iff φ h num y v hv hy).mpr ((p.residual_iff φ h num y v hv hy).mp he)
  · rw [if_neg he]
    exact mt (p.residual_iff φ h num y v hv hy).mpr he

end SHIGURE.RepairCharts.Equations.Pivots
