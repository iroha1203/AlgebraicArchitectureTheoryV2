import Formal.SHIGURE.Part6.RepairObservation.Strata.Optimum

/-! # Counting a tuple as one question

## Implementation notes

The same two rows and correction equation are offered as a single pair
or as two named scalar questions. A missed coordinate hides its unit
vector. Thus the numerical query count sees the grouping of the answers
although the two full matrices convey the same information.
-/

noncomputable section
namespace SHIGURE.RepairCharts.Tuples

open Matrix Query Query.Decision

variable (k : Type*) [Field k]

/-- A two-coordinate identity correction and identity observation matrix. -/
def system : Equations k Unit Bool Bool Bool Bool := ⟨0, 0, 1, 0, 1, 1⟩

local notation "E" => system k

/-- Every input is consistent with the known rows. -/
theorem input (v : Bool → k) : v ∈ (E).inputs := zero_mulVec _

/-- Every input is its own correction. -/
theorem soluble (v : Bool → k) : (E).problem.Solvable v :=
  ⟨v, (zero_add _).symm⟩

variable {J : Type*} {D : J → Type*} (row : ∀ j, D j → Bool)

/-- Each component of an answer reads the nominated input coordinate. -/
theorem read (j : J) (v : Bool → k) (d : D j) :
    (E).question row j v d = v (row j d) :=
  congrFun (one_mulVec v) _

/-- A set of names suffices exactly when its answers cover both coordinates. -/
theorem enough (s : Finset J) :
    ((E).profile row).corrects s ↔ ∀ b, ∃ j ∈ s, ∃ d, row j d = b := by
  let x : (E).inputs := ⟨0, input k 0⟩
  refine ((E).problem.corrects_iff ((E).question row) (E).shape
    (x := x) (soluble k _) s).trans ?_
  refine (Correction.covers_iff _ _ _ s).trans ?_
  constructor
  · intro h b
    by_contra hn
    let v : Bool → k := Pi.single b 1
    have hv (j : J) (hj : j ∈ s) : (E).question row j v = 0 := by
      funext d
      have ne : row j d ≠ b := fun e => hn ⟨j, hj, d, e⟩
      rw [read, Pi.zero_apply]
      exact Pi.single_eq_of_ne ne _
    have hz : (1 : Matrix Bool Bool k) *ᵥ v = 0 := h v (input k v) hv
    rw [one_mulVec] at hz
    have hb := congrFun hz b
    simp [v] at hb
  · intro h v _ hv
    change (1 : Matrix Bool Bool k) *ᵥ v = 0
    rw [one_mulVec]
    funext b
    obtain ⟨j, hj, d, rfl⟩ := h b
    exact (read k row j v d).symm.trans (congrFun (hv j hj) d)

/-- If all rows are available and each name has an exclusive row, the
adaptive numerical optimum is exactly the number of names. -/
theorem all_needed [Fintype J] (cover : ∀ b, ∃ j d, row j d = b)
    (exclusive : ∀ j, ∃ b, ∀ l d, row l d = b → l = j) :
    (E).costs row = (0, (Fintype.card J : ℕ∞)) := by
  rw [(E).costs_minimum]
  apply Prod.ext
  · have hs : ((E).profile row).decides ((∅ : Finset J) : Set J) :=
      (selects_iff_common _ _).mpr fun _ =>
        ⟨true, fun x _ => ((E).problem.decide_true _).mpr (soluble k x.val)⟩
    exact bot_unique (minCount_le (P := fun s : Finset J => ((E).profile row).decides s)
      (s := ∅) hs)
  · change minCount (fun s : Finset J => ((E).profile row).corrects s) =
      (Fintype.card J : ℕ∞)
    apply le_antisymm
    · have hs : ((E).profile row).corrects (Finset.univ : Finset J) := by
        apply (enough k row Finset.univ).mpr
        intro b
        obtain ⟨j, d, e⟩ := cover b
        exact ⟨j, Finset.mem_univ _, d, e⟩
      exact minCount_le (P := fun s : Finset J => ((E).profile row).corrects s)
        (s := Finset.univ) hs
    · apply le_minCount
      intro s hs
      have hu : Finset.univ ⊆ s := by
        intro j _
        obtain ⟨b, hb⟩ := exclusive j
        obtain ⟨l, hl, d, e⟩ := (enough k row s).mp hs b
        exact hb l d e ▸ hl
      exact_mod_cast (show Fintype.card J ≤ s.card from Finset.card_le_card hu)

/-- One two-dimensional reply costs one query. -/
theorem grouped : (E).costs (fun (_ : Unit) (b : Bool) => b) = (0, 1) := by
  simpa using all_needed k (fun (_ : Unit) (b : Bool) => b)
    (fun b => ⟨(), b, rfl⟩) (fun _ => ⟨false, fun _ _ _ => Subsingleton.elim _ _⟩)

/-- Splitting the same replies into two scalar names doubles the optimum. -/
theorem separate : (E).costs (fun (b : Bool) (_ : Unit) => b) = (0, 2) := by
  simpa using all_needed k (fun (b : Bool) (_ : Unit) => b)
    (fun b => ⟨b, (), rfl⟩) (fun b => ⟨b, fun _ _ e => e⟩)

end SHIGURE.RepairCharts.Tuples
