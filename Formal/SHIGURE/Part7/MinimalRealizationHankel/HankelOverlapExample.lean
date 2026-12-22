import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelChartOverlaps
import Mathlib.Algebra.Field.ZMod

/-! # Two distinct image coordinates for the same Hankel column

## Implementation notes

For a single input and two observations, use the column with entries
one and negative one. The two output coordinates are both admissible
pivots. The transition over the integers modulo four is nonidentity, but
after reduction modulo two it is the identity. This tests both the
coordinate change and its specialization at a nonflat coefficient map.
The example modulo six separates a chart cover from a single global pivot.
-/

namespace SHIGURE.MinimalScheme.HankelChart

open SHIGURE.RepairCharts

noncomputable section

/-- Select either output row and the only input column. -/
def selectRow (i : Fin 2) : Pivot (Fin 2) (Fin 1) 1 :=
  ⟨fun _ => i,fun _ => 0⟩

/-- Two observations differing by a sign. -/
def signedColumn (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 1) R :=
  Matrix.of fun i _ => if i = 0 then 1 else -1

variable (R : Type*) [CommRing R]

/-- Either observation gives a valid rank-one chart over any ring. -/
theorem signed_valid (i : Fin 2) : (selectRow i).Valid (signedColumn R) := by
  constructor
  · rw [Matrix.det_fin_one]
    change IsUnit (if i = 0 then (1 : R) else -1)
    split
    · exact isUnit_one
    · exact isUnit_one.neg
  · intro a b
    apply Matrix.det_zero_of_column_eq (show (0 : Fin 2) ≠ 1 by decide)
    intro k
    exact congrArg (signedColumn R (a k)) (Subsingleton.elim (b 0) (b 1))

/-- The transition is forced by the two projections of the same column. -/
theorem signed_transition :
    transition (selectRow 0) (selectRow 1) (signedColumn R) = -1 := by
  have top : projection (selectRow 0) (signedColumn R) = 1 := by
    ext i j
    rw [Matrix.one_apply, if_pos (Subsingleton.elim i j)]
    rfl
  have bottom : projection (selectRow 1) (signedColumn R) = -1 := by
    ext i j
    rw [Matrix.neg_apply, Matrix.one_apply, if_pos (Subsingleton.elim i j)]
    rfl
  have h := transition_projection (signed_valid R 0) (signed_valid R 1)
  rwa [top, Matrix.mul_one, bottom] at h

/-- The identity of the image can require a nonidentity matrix. After
specialization this very transition has become the identity matrix. -/
theorem modFour_transition :
    let A := signedColumn (ZMod 4)
    let p := selectRow 0
    let q := selectRow 1
    let φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _
    transition p q A ≠ 1 ∧ operation p q A A = -1 ∧
      transition p q (A.map φ) = 1 := by
  dsimp only
  have h := signed_transition (ZMod 4)
  refine ⟨?_,(transition_eq_operation (signed_valid _ 0) (signed_valid _ 1)).symm.trans h,?_⟩
  · rw [h]
    intro he
    have hh := congrArg (fun A : Matrix (Fin 1) (Fin 1) (ZMod 4) => A 0 0) he
    change (-(1 : Matrix (Fin 1) (Fin 1) (ZMod 4))) 0 0 =
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 4)) 0 0 at hh
    rw [Matrix.neg_apply, Matrix.one_apply_eq] at hh
    exact (by decide : -(1 : ZMod 4) ≠ 1) hh
  · rw [← transition_map (signed_valid _ 0) (signed_valid _ 1),h]
    ext i j
    rw [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.one_apply,
      if_pos (Subsingleton.elim i j),map_neg,map_one, if_pos (Subsingleton.elim i j)]
    decide

/-- The column is split over the whole ring, with neither entry a unit. -/
def coverColumn : Matrix (Fin 2) (Fin 1) (ZMod 6) :=
  Matrix.of fun i _ => if i = 0 then 2 else 3

/-- The chart cover of Theorem 23.10 cannot be replaced by picking one
globally invertible minor. The difference of the entries is one. -/
theorem cover_without_global_pivot :
    MinorRank coverColumn 1 ∧
    (∀ J : Ideal (ZMod 6), J ≠ ⊤ →
      ∃ p : Pivot (Fin 2) (Fin 1) 1, (p.block coverColumn).det ∉ J) ∧
    ∀ p : Pivot (Fin 2) (Fin 1) 1, ¬p.Valid coverColumn := by
  let L : Matrix (Fin 1) (Fin 2) (ZMod 6) := Matrix.of fun _ j => if j = 0 then -1 else 1
  have hl : L * coverColumn = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, if_pos (Subsingleton.elim i j)]
    change (-1 : ZMod 6) * 2 + 1 * 3 = 1
    decide
  have hr : MinorRank coverColumn 1 := by
    simpa only [Matrix.mul_one] using
      minorRank_of_split coverColumn 1 L 1 hl (Matrix.one_mul _)
  refine ⟨hr, hr.exists_pivot, ?_⟩
  intro p hp
  have hu := hp.unit
  rw [Matrix.det_fin_one] at hu
  change IsUnit (if p.row 0 = 0 then (2 : ZMod 6) else 3) at hu
  obtain ⟨u,he⟩ := hu
  have hc := ZMod.val_coe_unit_coprime u
  rw [he] at hc
  split at hc
  · exact (by decide : ¬Nat.Coprime (2 : ZMod 6).val 6) hc
  · exact (by decide : ¬Nat.Coprime (3 : ZMod 6).val 6) hc

end

end SHIGURE.MinimalScheme.HankelChart
