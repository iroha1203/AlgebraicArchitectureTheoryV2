import Formal.SHIGURE.Part4.Ariadne.NetworkRowsEquivalence
import Formal.SHIGURE.Part6.RepairObservation.Linear.Diagonal
import Formal.SHIGURE.Part6.RepairObservation.Linear.Rank

/-! # The three permitted readings in Example 21.7

The first two queries read the actual fixed loops of Example 11.14.
The difference has a separate name and price. It is not computed as a
pair of coordinate requests in a single step.

## Implementation notes

A tag of type `Option Bool` distinguishes the two primitive questions
and the additional independent question. The unknown input is the pair
of coefficients in the given order. Even after further restricting the
known fiber we keep the same menu.
-/

noncomputable section

namespace SHIGURE.Ariadne.Network.Readings
open Correction Module Query.Decision

/-- The allowed scalar questions. -/
def query : Option Bool → Dual F (F × F)
  | some false => LinearMap.fst F F F
  | some true => LinearMap.snd F F F
  | none => Diagonal.difference F

/-- The first query is the stated evaluation of the x loop. -/
theorem first (x y : F) :
    query (some false) (x, y) = ops true x y (loop .rx) 0 := by
  change x = x + 0
  rw [add_zero]

/-- The second query is the corresponding evaluation of the y loop. -/
theorem second (x y : F) :
    query (some true) (x, y) = ops true x y (loop .ry) 0 := by
  change y = y + 0
  rw [add_zero]

/-- The separately priced difference reads the stated combination. -/
theorem difference (x y : F) :
    query none (x, y) = ops true x y (loop .ry) 0 - ops true x y (loop .rx) 0 := by
  rw [← first, ← second]
  rfl

/-- With no known inputs, every displacement is possible. -/
theorem whole (x : (Set.univ : Set (F × F))) (v : F × F) :
    v ∈ (Set.univ : Set (F × F)) ↔ v - x.val ∈ (⊤ : Submodule F (F × F)) :=
  iff_of_true trivial Submodule.mem_top

/-- Two coordinate readings determine the full input. -/
theorem two_cover :
    covers query ⊤ LinearMap.id {some false, some true} := by
  rw [covers_iff]
  intro v _ h
  exact Prod.ext (h (some false) (by simp)) (h (some true) (by simp))

/-- Every sufficient family for the full right hand side must have at
least two members. This rules out each of the three one-query sets. -/
theorem two_needed {s : Finset (Option Bool)}
    (hs : covers query ⊤ LinearMap.id s) : 2 ≤ s.card := by
  have h := rank_le_card _ _ _ _ hs
  rw [LinearMap.id_comp, Submodule.range_subtype, finrank_top, finrank_prod] at h
  simpa using h

/-- Two readings are optimal for recovering the right hand side. -/
theorem right_hand_side_count : minCount (covers query ⊤ LinearMap.id) = 2 := by
  apply le_antisymm
  · exact (minCount_le two_cover).trans (by decide)
  · refine le_minCount fun s hs => ?_
    exact_mod_cast two_needed hs

end SHIGURE.Ariadne.Network.Readings
