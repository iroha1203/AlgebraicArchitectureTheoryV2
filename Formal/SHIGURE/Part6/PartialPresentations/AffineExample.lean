import Formal.SHIGURE.Part6.PartialPresentations.AffineCompletion

/-! # Recording the double of a shared integer (Theorem 18.3)

## Implementation notes

The two nullary quantities are a value and its double. The background
relates the quantities independently of the records. The first record
names the value with a slot and the second observes the double as d.
Thus one primitive coordinate suffices for (18.1). Keeping the slot
and the double as extra coordinates would require two redundant rows.
We vary only the recorded value to exercise both outcomes of the
integer test on this infinite carrier.
-/

namespace SHIGURE.Observation.AffineExample

open Smith Matrix

/-- The two labels of the integer quantities in this instance of Definition 18.1. -/
abbrev sig : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Bool
  totalArity := Empty.elim
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := fun _ => ⟨[], ()⟩

/-- Both the fixed sort and the name for the first quantity range over all integers. -/
abbrev frame : Frame sig := ⟨fun _ => ℤ, Set.univ, Unit, fun _ => ℤ⟩

/-- The record of a quantity uses its graph at the empty input tuple. -/
def entry (q : Bool) (y : Source frame ℤ) : Entry frame :=
  .output (.quantity q) .empty y

/-- The Part 1 graph rule for the two records of Definition 18.1. -/
theorem matches_iff (w : World frame) (q y) :
    Entry.Matches w (entry q y) ↔ w.quantity q .empty = y.read w :=
  w.model.graph_quantity_iff _ _ _

/-- Record the double as d, leaving the first quantity in the named slot. -/
def presentation (d : ℤ) : Presentation frame :=
  ⟨{w | w.quantity true .empty = 2 * w.quantity false .empty},
    {entry false (.slot () rfl), entry true (.known d)}⟩

/-- Read the background and both records in the same structural completion. -/
theorem mem_iff (d : ℤ) (w : World frame) :
    w ∈ (presentation d).Comp ↔
      w.quantity true .empty = 2 * w.quantity false .empty ∧
      w.quantity false .empty = w.slot () ∧ w.quantity true .empty = d := by
  rw [Presentation.mem_comp]
  simp [presentation, matches_iff, Source.read]

/-- Supply all tables and the assignment from the single primitive coordinate. -/
def world (x : ℤ) : World frame where
  total := fun f => nomatch f
  relation := fun r => nomatch r
  partialOp := fun p => nomatch p
  quantity := fun q _ => if q then 2 * x else x
  slot := fun _ => x

/-- Reconstruction satisfies the records exactly when the scalar equation holds. -/
theorem world_mem_iff (d x : ℤ) : world x ∈ (presentation d).Comp ↔ 2 * x = d := by
  rw [mem_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨rfl, rfl, h⟩⟩

/-- Equation (18.1) with zero origin, the full integer lattice and one observation. -/
def system (d : ℤ) : Smith.System ℤ 1 1 1 :=
  ⟨0, 1, Matrix.of fun _ _ => 2, fun _ => d⟩

/-- The identity generator parametrizes every point before testing the row. -/
theorem point_eq (d : ℤ) (x : Fin 1 → ℤ) : (system d).point x = x := by
  change 0 + (1 : Mat ℤ 1 1) *ᵥ x = x
  rw [Matrix.one_mulVec, zero_add]

/-- Reduction of the single matrix row in (18.1) to integer arithmetic. -/
theorem admits_iff (d : ℤ) (x : Fin 1 → ℤ) :
    (system d).Admits x ↔ 2 * x 0 = d := by
  have row (i) : ((system d).constraints *ᵥ x) i = 2 * x 0 := by
    simp [system, Matrix.mulVec, dotProduct]
  constructor
  · intro h
    exact (row 0).symm.trans (congrFun h.2 0)
  · intro h
    exact ⟨⟨x, (point_eq d x).symm⟩, funext fun i => (row i).trans h⟩

/-- Theorem 18.3 coordinate correspondence, constructed uniformly for every record d. -/
def affine (d : ℤ) : Affine (presentation d) (system d) where
  coord w _ := w.quantity false .empty
  sound w hw := by
    obtain ⟨hb, _, hd⟩ := (mem_iff d w).mp hw
    exact (admits_iff d _).mpr (hb.symm.trans hd)
  decode x hx := ⟨world (x 0), (world_mem_iff d _).mpr ((admits_iff d x).mp hx)⟩
  recover x _ := funext fun i => congrArg x (Subsingleton.elim 0 i)

/-- The named value one realizes the observation two, excluding every failed row. -/
theorem no_obstruction : IsEmpty (Obstruction (system 2) integerStrategy) :=
  ⟨fun e => e.impossible ⟨fun _ => 1, (admits_iff 2 _).mpr (by decide)⟩⟩

/-- The integer test in Theorem 18.3 returns a completion with the correct
quantity and slot assignment when the recorded double is two. -/
theorem integerTest_two :
    ∃ w : ↥(presentation 2).Comp, (affine 2).integerTest = .found w ∧
      w.val.quantity false .empty = 1 ∧ w.val.slot () = 1 := by
  cases (affine 2).integerTest with
  | found w =>
    obtain ⟨hb, hs, hd⟩ := (mem_iff 2 w.val).mp w.property
    have h : 2 * (w.val.quantity false .empty : ℤ) = 2 := hb.symm.trans hd
    have hx : (w.val.quantity false .empty : ℤ) = 1 :=
      mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) (h.trans (mul_one 2).symm)
    exact ⟨w, rfl, hx, hs.symm.trans hx⟩
  | failed e _ => exact (no_obstruction.false e).elim

/-- With the same background, an odd observation precludes every integral point. -/
theorem no_point_three : ¬ ∃ x, (system 3).Admits x := by
  rintro ⟨x, hx⟩
  have h := (admits_iff 3 x).mp hx
  omega

/-- Theorem 18.3 retains an offending row and certifies the empty completion fiber. -/
theorem integerTest_three :
    ∃ (e : Obstruction (system 3) integerStrategy) (h : ¬ (presentation 3).Comp.Nonempty),
      (affine 3).integerTest = .failed e h := by
  cases (affine 3).integerTest with
  | found w => exact (no_point_three ⟨_, (affine 3).sound _ w.property⟩).elim
  | failed e h => exact ⟨e, h, rfl⟩

end SHIGURE.Observation.AffineExample
