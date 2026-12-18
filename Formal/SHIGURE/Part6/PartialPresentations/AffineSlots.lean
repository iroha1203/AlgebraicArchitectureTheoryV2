import Formal.SHIGURE.Part6.PartialPresentations.AffineCompletion
import Formal.SHIGURE.Part6.PartialPresentations.RowFilter
import Formal.SHIGURE.Part6.PartialPresentations.KernelInclusion
import Formal.SHIGURE.Part6.PartialPresentations.SlotSupport

/-! # Linear observations of affine completions (Theorem 18.12)

## Implementation notes

A block of rows represents each slot. Only equality of the represented
values matters. This allows dependent slot types without imposing a common
codomain. The affine output has a fixed offset, which cancels in pairwise
comparisons. The parameter matrix can have redundant columns over either
coefficient domain in Theorem 18.3.
-/

namespace SHIGURE.Observation.Affine

open Matrix Smith
universe u v
variable {σ : Signature.{u}} {F : Frame σ} {P : Presentation F}
variable {R : Type v} [CommRing R] {l m n k r : ℕ} {S : Smith.System R m n k}
variable (a : Affine P S)

/-- Representation of slot comparisons by blocks of linear observations. -/
structure LinearSlots (l : ℕ) where
  /-- Slot whose values can be compared by means of this row. -/
  owner : Fin l → F.Slot
  /-- Linear part of the slot readings. -/
  rows : Mat R l n
  /-- Each block detects precisely the changes of its slot on completions. -/
  compare : ∀ i (w z : ↥P.Comp), w.val.slot i = z.val.slot i ↔
    ∀ j, owner j = i → (rows *ᵥ a.coord w.val) j = (rows *ᵥ a.coord z.val) j

/-- Affine output on structural completions. -/
def output (B : Mat R r n) (b : Fin r → R) (w : ↥P.Comp) : Fin r → R :=
  B *ᵥ a.coord w.val + b

/-- The offset disappears on differences. -/
theorem output_eq_iff (B : Mat R r n) (b : Fin r → R) (w z : ↥P.Comp) :
    a.output B b w = a.output B b z ↔ B *ᵥ (a.coord w.val - a.coord z.val) = 0 := by
  rw [output, output, add_left_inj, mulVec_sub, sub_eq_zero]

variable {a} (L : a.LinearSlots l) [DecidableEq F.Slot] (J : Finset F.Slot)

/-- Only the rows belonging to selected slots enter the kernel test. -/
def LinearSlots.selected :
    Mat R (retainedRows (some ∘ L.owner) J).length n :=
  L.rows.submatrix (retainedRows (some ∘ L.owner) J).get id

/-- Observation equality is equivalent to killing the coordinate difference. -/
theorem LinearSlots.agree_iff (w z : ↥P.Comp) :
    (∀ i ∈ J, w.val.slot i = z.val.slot i) ↔
      L.selected J *ᵥ (a.coord w.val - a.coord z.val) = 0 := by
  rw [mulVec_sub, sub_eq_zero, funext_iff]
  refine Iff.trans ?_ (List.forall_mem_iff_get (l := retainedRows (some ∘ L.owner) J)
    (p := fun j => (L.rows *ᵥ a.coord w.val) j = (L.rows *ᵥ a.coord z.val) j))
  simp only [L.compare, mem_retainedRows_iff, Function.comp_apply, reduceCtorEq,
    false_or, Option.some.injEq]
  exact ⟨fun h j ⟨i, hi, hj⟩ => h i hi j hj, fun h i hi j hj => h j ⟨i, hi, hj⟩⟩

variable [IsDomain R] [DecidableEq R] (D : Strategy R) (B : Mat R r n) (b : Fin r → R)

/-- Theorem 18.12. The possible coordinate differences are exactly the
directions from Theorem 18.3. In particular, every kernel witness creates
two completions agreeing on the selected slots. -/
theorem LinearSlots.sufficient_iff_kernel (hne : P.Comp.Nonempty) :
    Sufficient (a.output B b) (J : Set F.Slot) ↔
      ∀ t, (L.selected J * S.directions D) *ᵥ t = 0 → (B * S.directions D) *ᵥ t = 0 := by
  rw [sufficient_iff]
  simp only [Finset.mem_coe, L.agree_iff, output_eq_iff, ← Matrix.mulVec_mulVec]
  constructor
  · intro h t
    obtain ⟨w, hw⟩ := hne
    obtain ⟨y, hy, e⟩ := (a.all_coordinates D hw _).mpr ⟨t, rfl⟩
    have step := h ⟨y, hy⟩ ⟨w, hw⟩
    simpa only [e, add_sub_cancel_left] using step
  · intro h w z
    obtain ⟨t, e⟩ := (a.all_coordinates D z.property _).mp ⟨w.val, w.property, rfl⟩
    rw [e, add_sub_cancel_left]
    exact h t

include L D in
/-- Decide sufficiency over the integers or an effective field by elimination
on the selected rows of the direction matrix. -/
def LinearSlots.decideSufficient (hne : P.Comp.Nonempty) :
    Decidable (Sufficient (a.output B b) (J : Set F.Slot)) :=
  @decidable_of_iff _ _ (L.sufficient_iff_kernel J D B b hne).symm
    (decideKernelInclusion D _ _)

end SHIGURE.Observation.Affine
