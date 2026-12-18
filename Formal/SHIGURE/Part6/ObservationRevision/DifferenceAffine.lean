import Formal.SHIGURE.Part6.ObservationRevision.AffineSearch
import Formal.SHIGURE.Part6.ObservationRevision.DifferenceSupports

/-! # Affine search for the two supports in Example 19.13

## Implementation notes

Use the two free integer parameters ξ and η to generate all triples
with ω = ξ − η. A diagonal matrix imposes the selected zero readings.
The question on the original structures is the single affine equation
ω = 0 on this lattice, for every selection of candidates.
-/

namespace SHIGURE.Observation.DifferenceRecords
open Smith Matrix

/-- Each selected record contributes its coordinate equation. -/
def lattice (s : Finset (Fin 3)) : Smith.System ℤ 3 3 2 where
  origin := 0
  generators := Matrix.of fun i j =>
    if i = 0 then if j = 0 then 1 else 0
    else if i = 1 then if j = 0 then 0 else 1
    else if j = 0 then 1 else -1
  constraints := diagonal fun i => if i ∈ s then 1 else 0
  target := 0

/-- The two parameters are the first two measurements. -/
theorem point (s) (t : Fin 2 → ℤ) :
    (lattice s).point t 0 = t 0 ∧ (lattice s).point t 1 = t 1 ∧
      (lattice s).point t 2 = t 0 - t 1 := by
  change (0 + (lattice s).generators *ᵥ t : Fin 3 → ℤ) 0 = _ ∧
    (0 + (lattice s).generators *ᵥ t : Fin 3 → ℤ) 1 = _ ∧
    (0 + (lattice s).generators *ᵥ t : Fin 3 → ℤ) 2 = _
  simp [lattice, mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]

/-- The system captures precisely the background and the active observations. -/
theorem admits (s) (x : Fin 3 → ℤ) :
    (lattice s).Admits x ↔ difference x ∧ ∀ i ∈ s, x i = 0 := by
  change (∃ t, x = (lattice s).point t) ∧ (lattice s).constraints *ᵥ x = 0 ↔ _
  apply and_congr
  · constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨h₀, h₁, h₂⟩ := point s t
      exact h₂.trans (congrArg₂ (· - ·) h₀ h₁).symm
    · intro h
      let t : Fin 2 → ℤ := fun i => if i = 0 then x 0 else x 1
      obtain ⟨h₀, h₁, h₂⟩ := point s t
      refine ⟨t, funext fun i => ?_⟩
      have cases₃ : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases cases₃ i with rfl | rfl | rfl
      · exact h₀.symm
      · exact h₁.symm
      · exact h.trans h₂.symm
  · rw [funext_iff]
    apply forall_congr'
    intro i
    by_cases h : i ∈ s <;> simp [lattice, mulVec_diagonal, h]

/-- An actual coordinate correspondence for every selection. -/
def encoding (s : Finset (Fin 3)) : Affine (data.select s) (lattice s) where
  coord := coord
  sound _ hw := (admits _ _).mpr ((mem_iff _ _).mp hw)
  decode x hx := ⟨world x, (mem_iff _ _).mpr ((admits _ _).mp hx)⟩
  recover _ _ := rfl

/-- Read just the last coordinate. -/
def lastRow : Mat ℤ 1 3 := Matrix.of fun _ j => if j = 2 then 1 else 0

/-- Recover the formula from the affine test on actual completions. -/
theorem equation (s : Finset (Fin 3)) (w) (hw : w ∈ (data.select s).Comp) :
    question w ↔ lastRow *ᵥ (encoding s).coord w = 0 := by
  have hd : coord w 2 = coord w 0 - coord w 1 := ((mem_iff _ _).mp hw).1
  change question w ↔ lastRow *ᵥ coord w = 0
  simp [question_iff, lastRow, funext_iff, mulVec, dotProduct, hd, sub_eq_zero]

/-- The integer elimination decision of Proposition 19.12. -/
def test : data.Test question true :=
  data.affineTest (m := fun _ => 3) (n := fun _ => 3) (k := fun _ => 2) (q := fun _ => 1)
    (S := lattice) question true encoding integerStrategy (fun _ => lastRow) (fun _ => 0) equation

/-- The three candidates in their original order. -/
def labels : Enumeration (Fin 3) := ⟨[0, 1, 2], by decide⟩

/-- Integer elimination lists exactly the two supports. -/
theorem listed (s : Finset (Fin 3)) :
    s ∈ data.supports question true labels test ↔ (s : Set (Fin 3)) = {2} ∨
      (s : Set (Fin 3)) = {0, 1} :=
  (data.mem_supports _ _ _ _ s).trans (minimal_iff _)

end SHIGURE.Observation.DifferenceRecords
