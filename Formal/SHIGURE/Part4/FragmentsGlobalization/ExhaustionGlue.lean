import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionCells

/-! # Unique cochain recovery along the sequence in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open Ariadne.Piece CountableTower
variable {I : Type u} (A : I → Type v) [∀ i, AddCommGroup (A i)]
  (P : Set I) {U : ℕ → Set I} (m : Monotone U)

/-- Compatibility of adjacent stages suffices at every distance. -/
theorem compare (x : Sections A P m) {i j : ℕ} (h : i ≤ j) :
    restrict A P (m h) (x.val j) = x.val i := by
  induction h with
  | refl => rfl
  | @step j h ih =>
    have e := (mem_limit_iff (M := fun n => ↥(Relative A P (U n)))
      (step A P m) _).mp x.property j
    exact (restrict_trans A P (m h) (m (Nat.le_succ j)) (x.val (j+1))).symm.trans
      ((congrArg (restrict A P (m h)) e.symm).trans ih)

/-- The relative gluing theorem only needs agreement on intersections,
which follows here by reading a common later stage. -/
theorem glue (cov : ∀ i, ∃ n, i ∈ U n) (x : Sections A P m) :
    ∃! d : Global A P, ∀ n, project A P (U n) d = x.val n := by
  apply existsUnique_project_eq A P U cov
  intro i j
  rw [← compare A P m x (le_max_left i j), ← compare A P m x (le_max_right i j),
    restrict_trans, restrict_trans]

/-- The comparison is bijective on actual cochains at this degree. -/
theorem bijective (cov : ∀ i, ∃ n, i ∈ U n) :
    Function.Bijective (family A P m) := by
  constructor
  · intro a b h
    exact eq_of_project_eq A P U cov fun n => congrFun (congrArg Subtype.val h) n
  · intro x
    obtain ⟨y,e,_⟩ := glue A P m cov x
    exact ⟨y,Subtype.ext (funext e)⟩

/-- Integer-linear comparison with the limit of the restricted modules. -/
def equivalence (cov : ∀ i, ∃ n, i ∈ U n) :
    Global A P ≃ₗ[ℤ] Sections A P m :=
  LinearEquiv.ofBijective _ (bijective A P m cov)

end SHIGURE.Exhaustion
