import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryProfile
import Formal.SHIGURE.Part1.ValueFragmentExamples

/-! # Two families of observed prefixes in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
namespace Profile.Test
open ValueFragment.SupportFailure

/-- The observed keys of a prefix. -/
def interval (n : ℕ) : Set ℕ := {j | j ≤ n}

/-- Observe the same bit in a prefix through the reader of Chapter 3. -/
def bits (f : ℕ → Bool) (n : ℕ) : Sheet (fun _ : ℕ => Bool) (interval n) :=
  fun j h => observe f n ⟨j,Nat.lt_succ_of_le h⟩

/-- The bit sheet is the ordinary raw answer from the Chapter 3
schema, including answers without a separate output name. -/
theorem bits_read (f : ℕ → Bool) (n : ℕ) (i : Fin (n+1)) :
    ((schema n).read (structureOf f) (samples n)).answer i =
      (show ValueFragment.Query.Answer (structureOf f).carrier ((schema n).query i) from
        some ⟨bits f n i.val (Nat.le_of_lt_succ i.isLt)⟩) :=
  read_answer f n i

/-- The active coordinates of a single spike have a common profile. -/
theorem spike (m : ℕ) :
    fits (bits (fun j => decide (j = m))) (fun _ : Unit => id)
      (fun _ b => b = true) (fun _ => {m}) := by
  intro i x j p h
  exact Finset.mem_singleton.mpr (of_decide_eq_true h)

/-- Each prefix alone of the all-true sequence has a finite-support
realization, but no single profile works across the prefixes. -/
theorem no_profile :
    (∀ n, ∃ f : FiniteSequence, observe f.val n = allTrue n) ∧
    ¬ ∃ D, fits (bits (fun _ => true)) (fun _ : Unit => id)
      (fun _ b => b = true) D := by
  refine ⟨fun n => ⟨extend _,observe_extend _⟩,?_⟩
  rintro ⟨D,h⟩
  have full : Set.univ ⊆ (D () : Set ℕ) := by
    intro j _
    exact h j () j (Nat.le_refl j) rfl
  exact Set.infinite_univ ((D ()).finite_toSet.subset full)

end Profile.Test

end SHIGURE.Queries
