import Formal.SHIGURE.Part6.RepairObservation.Charts.Observed

/-! # Factoring the numerical right hand side on the chart

## Implementation notes

Use the pivot of Q inside the stacked matrix with B below it. The upper
rank equation of (21.11) for that stack is imposed by the chart ideal.
Reading its lower rows in the reconstruction formula gives the multiplier
U itself and the matrix equality B = UQ over the chart ring.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Matrix

namespace Pivot

variable {I : Type*} {N : Type*} {P : Type*} {R : Type*} [CommRing R]
  {r : ℕ} (p : Pivot I N r) (A : Matrix I N R) (B : Matrix P N R)

/-- The chosen minor in the top rows of the stacked matrix. -/
def stacked (p : Pivot I N r) (P : Type*) : Pivot (I ⊕ P) N r :=
  ⟨Sum.inl ∘ p.row, p.col⟩

variable [DecidableEq I]

/-- The explicit matrix of coefficients expressing B in the chosen rows
of A. Only the determinant of the given pivot is inverted. -/
def multiplier : Matrix P I R :=
  B.submatrix id p.col * (p.block A)⁻¹ * (1 : Matrix I I R).submatrix p.row id

/-- The stacked higher minors force the factorization as an equality
in the coefficient ring. -/
theorem multiplier_eq [Fintype I] (hu : IsUnit (p.block A).det)
    (hv : Vanishes (fromRows A B) (r + 1)) : B = p.multiplier A B * A := by
  have hp : (p.stacked P).Valid (fromRows A B) := ⟨hu, hv⟩
  have e : (1 : Matrix I I R).submatrix p.row id * A = A.submatrix p.row id :=
    one_submatrix_mul p.row (Equiv.refl _) A
  rw [multiplier, Matrix.mul_assoc _ _ A, e]
  ext i j
  exact congrArg (fun M => M (Sum.inr i) j) hp.expand

/-- The multiplier is a regular matrix on the pivot chart. -/
theorem map_multiplier (h : p.Valid A) {T : Type*} [CommRing T] (φ : R →+* T) :
    (p.multiplier A B).map φ = p.multiplier (A.map φ) (B.map φ) := by
  have ho : ((1 : Matrix I I R).submatrix p.row id).map φ =
      (1 : Matrix I I T).submatrix p.row id := by
    ext i j
    simp [one_apply]
  rw [multiplier, Matrix.map_mul, Matrix.map_mul, map_inverse _ h.unit, ho]
  rfl

end Pivot

namespace Equations.Pivots

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {E : Equations R I N P H J} {t : PrimeSpectrum R}
  [Fintype N] [Fintype H] (p : E.Pivots t) (φ : R →+* S) [DecidableEq I] [DecidableEq J]

/-- The matrix U_J of Proposition 21.13, calculated in the chart coordinates. -/
def factor : Matrix P (I ⊕ J) S :=
  p.observation.multiplier (E.map φ).Q (E.map φ).B

variable [Fintype I] [Fintype J]

/-- The numerical kernel condition at a residue point implies B = U_J Q_J
over the entire chart. The higher minors come from the common partition. -/
theorem factor_eq (h : Realizes p.conditions t φ)
    (num : ∀ w, (E.atPoint t).L *ᵥ w = 0 → (E.atPoint t).O *ᵥ w = 0 →
      (E.atPoint t).B *ᵥ w = 0) :
    (E.map φ).B = p.factor φ * (E.map φ).Q := by
  have he : (fiber (fromRows E.Q E.B) t).rank = (fiber E.Q t).rank := by
    simp only [fiber, fromRows_map, map_Q]
    exact (E.atPoint t).numerical_iff.mp num
  have hv := ((pivot_iff p.numerical_valid).mp h.right.right.right).higher
  rw [he, fromRows_map, map_Q] at hv
  exact p.observation.multiplier_eq _ _ (p.observation_chart φ h).unit hv

/-- All inputs with the specified known and observed values have the same
input contribution to the repair equation, computed without solving for v. -/
theorem read_B (h : Realizes p.conditions t φ)
    (num : ∀ w, (E.atPoint t).L *ᵥ w = 0 → (E.atPoint t).O *ᵥ w = 0 →
      (E.atPoint t).B *ᵥ w = 0)
    (y : J → S) (v : N → S) (hv : (E.map φ).L *ᵥ v = (E.map φ).s)
    (hy : (E.map φ).O *ᵥ v = y) :
    (E.map φ).B *ᵥ v = p.factor φ *ᵥ Sum.elim (E.map φ).s y := by
  rw [p.factor_eq φ h num, ← mulVec_mulVec, ((E.map φ).Q_eq v y).mpr ⟨hv, hy⟩]

end Equations.Pivots

end SHIGURE.RepairCharts
