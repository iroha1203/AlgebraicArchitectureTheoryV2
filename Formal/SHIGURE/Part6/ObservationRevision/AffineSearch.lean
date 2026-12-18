import Formal.SHIGURE.Part6.ObservationRevision.ConflictSearch
import Formal.SHIGURE.Part6.ObservationRevision.SupportSearch
import Formal.SHIGURE.Part6.PartialPresentations.AffineDecision

/-! # Affine tests for Theorem 19.9 and Proposition 19.12

## Implementation notes

The shape and encoding may depend on the selection, as when deleting
rows changes the number of equations. Only agreement with the question
on actual completions is required. The value returned by Proposition
18.9 already distinguishes an empty fiber from definite refutation.
-/

namespace SHIGURE.Observation
open Smith Matrix

universe u v w
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v}
  {R : Type w} [CommRing R] [IsDomain R] [DecidableEq R]
  {m n k q : Finset ι → ℕ} {S : ∀ s, Smith.System R (m s) (n s) (k s)}

namespace Sources
variable (D : Sources F ι) (a : ∀ s : Finset ι, Affine (D.join s) (S s)) (r : Strategy R)

/-- The consistency test of Theorem 18.3 for each source selection. -/
def affineTest (s : Finset ι) : Decidable (D.join s).Comp.Nonempty :=
  ((a s).test r).decision

/-- The elimination tests find every minimal source conflict. -/
theorem mem_affine_conflicts [DecidableEq ι] (e : Enumeration ι) (s : Finset ι) :
    s ∈ D.conflicts e (D.affineTest a r) ↔
      Minimal (fun J : Set ι => ¬ (D.join J).Comp.Nonempty) (s : Set ι) :=
  D.mem_conflicts e _ s

end Sources

namespace Candidates
variable (D : Candidates F ι) (p : World F → Prop) (v : Bool)
  (a : ∀ s : Finset ι, Affine (D.select s) (S s)) (r : Strategy R)
  (B : ∀ s, Mat R (q s) (n s)) (b : ∀ s, Fin (q s) → R)
  (eqn : ∀ s : Finset ι, ∀ w ∈ (D.select s).Comp, p w ↔ B s *ᵥ (a s).coord w = b s)

include eqn in
/-- The affine test handles inconsistency and both definite answers. -/
theorem supports_iff_affine (s : Finset ι) :
    D.Supports p v s ↔ (a s).testValue r (B s) (b s) = some (target v) := by
  rw [← Affine.value_eq_testValue]
  change D.Supports p v s ↔ D.Supports (fun w => B s *ᵥ (a s).coord w = b s) v s
  rw [D.supports_iff, D.supports_iff]
  exact and_congr_right' (forall_congr' fun w =>
    forall_congr' fun hw => by rw [eqn s w hw])

/-- Use integer or field elimination for each verification plan. -/
def affineTest : D.Test p v :=
  fun s => decidable_of_iff _ (D.supports_iff_affine p v a r B b eqn s).symm

/-- All minimal supports for an affine equation system. -/
theorem mem_affine_supports [DecidableEq ι] (e : Enumeration ι) (s : Finset ι) :
    s ∈ D.supports p v e (D.affineTest p v a r B b eqn) ↔
      Minimal (D.Supports p v) (s : Set ι) :=
  D.mem_supports p v e _ s

end Candidates
end SHIGURE.Observation
