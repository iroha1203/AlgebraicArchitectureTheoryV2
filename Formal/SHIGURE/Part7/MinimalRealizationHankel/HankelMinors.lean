import Formal.SHIGURE.Part4.HomologicalFoundations.MinorProduct
import Formal.SHIGURE.Part6.RepairObservation.Charts.Schur

/-!
# Local determinantal equations of Theorem 23.10

We use the minor ideals of Part 4 and the pivot blocks and Schur
complement of Part 6. The equations are over a commutative ring,
including rings with nilpotents.

## Implementation notes

Let A denote the whole matrix and B the chosen pivot block. In the
coordinates on the image given by the selected rows, the quotient is
the row submatrix of A. The inclusion is the selected columns of A
times the inverse of B. These coordinates allow the use of the
bordered-minor identity without an ordering on the complementary rows.
-/

namespace SHIGURE.MinimalScheme.HankelChart

open SHIGURE.RepairCharts

noncomputable section

variable {R : Type*} [CommRing R] {I : Type*} {J : Type*}
variable {I' : Type*} {J' : Type*} {r r' : ℕ}

/-- The two ideal equalities of Condition 1 in the actual section ring.
At rank zero the empty minor generates the unit ideal. -/
def MinorRank (A : Matrix I J R) (r : ℕ) : Prop :=
  Fitting.minors A (r + 1) = ⊥ ∧ Fitting.minors A r = ⊤

/-- The quotient in the coordinates of the selected output rows. -/
def projection (p : Pivot I J r) (A : Matrix I J R) : Matrix (Fin r) J R :=
  A.submatrix p.row id

/-- The selected columns divided by the pivot on a valid chart. -/
def inclusion (p : Pivot I J r) (A : Matrix I J R) : Matrix I (Fin r) R :=
  A.submatrix id p.col * (p.block A)⁻¹

/-- Taking the selected rows retracts the image inclusion on a valid chart. -/
def retraction [DecidableEq I] (p : Pivot I J r) : Matrix (Fin r) I R :=
  (1 : Matrix I I R).submatrix p.row id

/-- The chosen columns of the identity times the inverse pivot give a section
of the quotient on a valid chart. -/
def rightInverse [DecidableEq J] (p : Pivot I J r) (A : Matrix I J R) :
    Matrix J (Fin r) R :=
  (1 : Matrix J J R).submatrix id p.col * (p.block A)⁻¹

/-- The operation matrix on a pair of valid charts when the shifted matrix
annihilates the source kernel and lands in the target image. -/
def operation [Fintype I'] [Fintype J] [DecidableEq I'] [DecidableEq J]
    (p : Pivot I J r) (p' : Pivot I' J' r') (A : Matrix I J R) (G : Matrix I' J R) :
    Matrix (Fin r') (Fin r) R :=
  retraction p' * G * rightInverse p A

variable {A : Matrix I J R} {p : Pivot I J r}

/-- Vanishing of the upper determinantal ideal gives all higher equations
in the chart ring itself. -/
theorem MinorRank.higher (h : MinorRank A r) : Vanishes A (r + 1) := by
  intro i j
  have hi := Fitting.minor_mem A i j
  rw [h.1] at hi
  exact hi

/-- The two ideal conditions persist under arbitrary homomorphisms of rings. -/
theorem MinorRank.map (h : MinorRank A r) {T : Type*} [CommRing T] (φ : R →+* T) :
    MinorRank (A.map φ) r := by
  simp only [MinorRank, Fitting.minors_map, h.1, h.2, Ideal.map_bot, Ideal.map_top, and_self]

/-- At every proper ideal there is a specified minor outside that ideal. -/
theorem MinorRank.exists_pivot (h : MinorRank A r) (J₀ : Ideal R) (hp : J₀ ≠ ⊤) :
    ∃ p : Pivot I J r, (p.block A).det ∉ J₀ := by
  by_contra! hn
  apply hp
  apply top_unique
  rw [← h.2]
  exact Fitting.minors_le fun i j => hn ⟨i, j⟩

/-- Rank zero imposes precisely the vanishing of every entry. -/
theorem minorRank_zero_iff (A : Matrix I J R) : MinorRank A 0 ↔ A = 0 := by
  constructor
  · exact fun h => (vanishes_one_iff A).mp h.higher
  · rintro rfl
    refine ⟨eq_bot_iff.mpr (Fitting.minors_le ?_), Fitting.minors_zero _⟩
    intro i j
    rw [Matrix.det_fin_one]
    exact Ideal.zero_mem _

/-- A split quotient followed by a split inclusion has precisely the two
required ideals, by the two multiplication inequalities of Part 4. -/
theorem minorRank_of_split [Fintype I] [Fintype J]
    (U : Matrix I (Fin r) R) (V : Matrix (Fin r) J R)
    (L : Matrix (Fin r) I R) (S : Matrix J (Fin r) R)
    (hu : L * U = 1) (hv : V * S = 1) : MinorRank (U * V) r := by
  constructor
  · apply eq_bot_iff.mpr
    refine (Fitting.minors_mul_le_left U V _).trans ?_
    exact le_of_eq (Fitting.minors_eq_bot U (by right; simp))
  · have le : Fitting.minors (L * (U * V) * S) r ≤ Fitting.minors (U * V) r :=
      (Fitting.minors_mul_le_left _ _ _).trans (Fitting.minors_mul_le_right _ _ _)
    rw [← Matrix.mul_assoc L, hu, Matrix.one_mul, hv] at le
    apply (Ideal.eq_top_iff_one _).mpr
    apply le
    have h := Fitting.minor_mem (1 : Matrix (Fin r) (Fin r) R)
      (id : Fin r → Fin r) id
    simpa only [Matrix.submatrix_id_id, Matrix.det_one] using h

/-- The vanishing Schur complement gives the image factorization. -/
theorem inclusion_projection (h : p.Valid A) : inclusion p A * projection p A = A :=
  h.expand.symm

/-- Reading the pivot rows splits the image inclusion. -/
theorem retraction_inclusion [Fintype I] [DecidableEq I] (h : p.Valid A) :
    retraction (R := R) p * inclusion p A = 1 := by
  have e : retraction (R := R) p * A.submatrix id p.col = p.block A :=
    Matrix.one_submatrix_mul p.row (Equiv.refl _) (A.submatrix id p.col)
  rw [inclusion, ← Matrix.mul_assoc, e, (p.block A).mul_nonsing_inv h.unit]

/-- The chosen columns and inverse pivot split the quotient map. -/
theorem projection_rightInverse [Fintype J] [DecidableEq J] (h : p.Valid A) :
    projection p A * rightInverse p A = 1 := by
  have e : projection p A * (1 : Matrix J J R).submatrix id p.col = p.block A :=
    Matrix.mul_submatrix_one (Equiv.refl _) p.col _
  rw [rightInverse, ← Matrix.mul_assoc, e, (p.block A).mul_nonsing_inv h.unit]

/-- A single invertible minor and the upper equations imply the ideal condition. -/
theorem minorRank_of_pivot (h : p.Valid A) : MinorRank A r := by
  constructor
  · exact eq_bot_iff.mpr (Fitting.minors_le fun i j => h.higher i j)
  · exact (Ideal.eq_top_of_isUnit_mem _ (Fitting.minor_mem A p.row p.col) h.unit)

/-- Each chart operation is compatible with an arbitrary further change of
coefficients, by the regular inverse formula on the pivot open. -/
theorem operation_map [Fintype I'] [Fintype J] [DecidableEq I'] [DecidableEq J]
    (h : p.Valid A) (p' : Pivot I' J' r') (G : Matrix I' J R)
    {T : Type*} [CommRing T] (φ : R →+* T) :
    (operation p p' A G).map φ = operation p p' (A.map φ) (G.map φ) := by
  have hr : (retraction p' : Matrix (Fin r') I' R).map φ =
      (retraction p' : Matrix (Fin r') I' T) := by
    ext i j
    simp [retraction, Matrix.one_apply]
  have hs : ((1 : Matrix J J R).submatrix id p.col).map φ =
      (1 : Matrix J J T).submatrix id p.col := by
    ext i j
    simp [Matrix.one_apply]
  rw [operation, Matrix.map_mul, Matrix.map_mul, hr, rightInverse,
    Matrix.map_mul, hs, map_inverse _ h.unit]
  rfl

variable {B : Matrix I' J' R} {p' : Pivot I' J' r'}
variable [Fintype J] [Fintype I'] [DecidableEq I']

/-- If the target projector fixes the shifted matrix, the induced operation
agrees in the ambient output module with the shift on the chosen lifts.
Independence of the choice of lift is a separate kernel condition. -/
theorem inclusion_operation [DecidableEq J] (p : Pivot I J r) (A : Matrix I J R)
    (G : Matrix I' J R) (hi : inclusion p' B * retraction p' * G = G) :
    inclusion p' B * operation p p' A G = G * rightInverse p A := by
  rw [operation, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hi]

/-- The two splitting identities force every candidate operation matrix to
agree with the same formula. -/
theorem operation_unique [DecidableEq J] (ha : p.Valid A) (hb : p'.Valid B) (G : Matrix I' J R)
    (T : Matrix (Fin r') (Fin r) R) (ht : inclusion p' B * T * projection p A = G) :
    operation p p' A G = T := by
  rw [operation, ← ht, ← Matrix.mul_assoc (retraction (R := R) p'),
    ← Matrix.mul_assoc (retraction (R := R) p'), retraction_inclusion hb, Matrix.one_mul,
    Matrix.mul_assoc, projection_rightInverse ha, Matrix.mul_one]

end

end SHIGURE.MinimalScheme.HankelChart
