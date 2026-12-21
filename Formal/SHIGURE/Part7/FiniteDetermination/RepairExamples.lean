import Formal.SHIGURE.Part7.FiniteDetermination.RepairAlgorithm

/-! # Pivot termination and tests of the full output of Theorem 23.2

## Implementation notes

The field strategy always finishes its current pivot in one advance.
Inspecting the recursion itself identifies the smaller block of the next call.
Use the same network and the two demands tested before elimination.
The permitted translation acts transitively, although the isolated
vertex still produces an effective parameter for a nonidentity arrow.
The distinct points indexed by the whole scalar field also test that
the output is a parametrization even for infinite fields.
-/

namespace SHIGURE.RepairMatrices

open Smith

variable {K : Type*} [Field K] [DecidableEq K] {m n : ℕ}

/-- Theorem 23.2. At a normalized field pivot, the same-size improvement branch is impossible. -/
theorem field_advance_finishes (A : Mat K (m+1) (n+1)) (h : A 0 0 = 1) :
    ∃ s, (fieldStrategy K).advance A h = .inl s := by
  cases (fieldStrategy K).advance A h with
  | inl s => exact ⟨s, rfl⟩
  | inr t => exact False.elim t.spec.2

/-- A nonzero rectangular input has an initial pivot and the remaining rank
is the rank of its reduced block. This is the nonempty equation for the
field reduction in Theorem 23.2. -/
theorem fieldForm_rank_step (A : Mat K (m+1) (n+1)) (hne : A ≠ 0) :
    ∃ B : Mat K m n, (fieldForm A).diag.rank = (fieldForm B).diag.rank + 1 := by
  change ∃ B : Mat K m n, ((fieldStrategy K).reduce A).diag.rank =
    (fieldForm B).diag.rank + 1
  rw [Strategy.reduce.eq_3]
  split
  · rename_i h _
    exact (hne (Matrix.ext h)).elim
  · rename_i x _
    let r := (fieldStrategy K).toArithmetic.start A x.val.1 x.val.2 x.property
    let s := (fieldStrategy K).isolate r.mat r.spec
    exact ⟨s.rest, rfl⟩

/-- Each nonzero pivot in the actual reduction consumes one row and one column.
The smaller recursive call preserves precisely the number of free parameters. -/
theorem field_pivot_step (A : Mat K (m+1) (n+1)) (hne : A ≠ 0) :
    ∃ B : Mat K m n, (fieldForm A).diag.rank = (fieldForm B).diag.rank + 1 ∧
      nullity A = nullity B := by
  obtain ⟨B, hr⟩ := fieldForm_rank_step A hne
  refine ⟨B, hr, ?_⟩
  change n + 1 - (fieldForm A).diag.rank = n - (fieldForm B).diag.rank
  rw [hr, Nat.succ_sub_succ_eq_sub]

end SHIGURE.RepairMatrices

namespace SHIGURE.RepairMatrices.Test

open Matrix CategoryTheory Ariadne.EquationAction

variable (K : Type*) [Field K] [DecidableEq K]

local notation "N" => network K

/-- Demand zero returns a full table. Demand one on the very same system returns a row. -/
theorem computed_demands :
    (∃ x₀, (N).run 0 = .inl ((N).table x₀)) ∧
    (∃ ψ, (N).run 1 = .inr ψ ∧ ψ ᵥ* (N).D = 0 ∧ ψ ⬝ᵥ 1 ≠ 0) := by
  obtain ⟨x₀, hx, _⟩ := ((N).run_success 0).mp ⟨0, Matrix.mulVec_zero _⟩
  refine ⟨⟨x₀, hx⟩, ((N).run_failure 1).mp ?_⟩
  rintro ⟨x, hx⟩
  simp [network] at hx

/-- The computed columns include equal nonzero ends of a forbidden edge and exclude
both unequal ends and changes to the fixed vertex. -/
theorem computed_labels :
    (∃ t, (N).vertexBasis *ᵥ t = ![1, 1, 0, 0]) ∧
    (¬ ∃ t, (N).vertexBasis *ᵥ t = ![1, 0, 0, 0]) ∧
    (¬ ∃ t, (N).vertexBasis *ᵥ t = ![0, 0, 0, 1]) :=
  ⟨((N).mem_labels_iff _).mp (equal_ends K),
    ((N).mem_labels_iff _).not.mp (unequal_ends K),
    ((N).mem_labels_iff _).not.mp (moving_fixed K)⟩

/-- In this network every effect satisfies the zero face relation. -/
theorem chain (t : Fin (N).labelCount → K) : (N).D *ᵥ ((N).action *ᵥ t) = 0 :=
  Matrix.zero_mulVec _

local notation "Ω" => System.Action (N) (chain K) 0

/-- Each field element prescribes a numerical correction. -/
def point (s : K) : Ω :=
  points (N).D.mulVecLin (N).action.mulVecLin (chain K) 0
    ⟨fun _ => s, Matrix.zero_mulVec (m := Fin 1) (fun _ : Fin 1 => s)⟩

/-- The solution family retains the entire field, including for rational coefficients. -/
theorem point_injective : Function.Injective (point K) :=
  fun _ _ he => congrArg (fun x : Ω => value x 0) he

/-- The permitted edge can be shifted by any amount by moving both forbidden ends together. -/
theorem transitive (x y : Ω) : Nonempty (x ⟶ y) := by
  let h := value y - value x
  let w := ![h 0, h 0, 0, 0]
  have hf : (N).fixed *ᵥ w = 0 := by
    funext i
    simp [network, w, mulVec, dotProduct, Fin.sum_univ_four]
  have he : (N).incidence *ᵥ w = (N).embed *ᵥ h := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [network, w, mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨move x y ((N).readPair w h) ?_⟩
  change value y = value x + (N).action *ᵥ (N).readPair w h
  rw [((N).pair_readPair hf he).2, add_sub_cancel]

/-- The action is transitive and yet every object has a nonidentity automorphism.
Its parameter can be read from the stabilizer matrix. -/
theorem nontrivial_aut (x : Ω) : ∃ g : Aut x, g ≠ 1 := by
  obtain ⟨t, ht⟩ := ((N).mem_stabilizer_iff _).mp (isolated K).1
  refine ⟨(N).autCoordinates (chain K) x (.ofAdd t), fun he => ?_⟩
  have h := (N).autCoordinates_vertex (chain K) x t
  rw [he, ht] at h
  change (N).vertexBasis *ᵥ 0 = ![0, 0, 1, 0] at h
  rw [Matrix.mulVec_zero] at h
  exact (isolated K).2 h.symm

/-- Even in dimension zero, a successful run returns an origin in the given vector space. -/
theorem empty :
    let S : System K 0 0 0 0 0 := ⟨0, 0, 0, 0⟩
    ∃ x₀, S.run 0 = .inl (S.table x₀) ∧ S.D *ᵥ x₀ = 0 := by
  intro S
  exact (S.run_success 0).mp ⟨0, Matrix.mulVec_zero _⟩

end SHIGURE.RepairMatrices.Test
