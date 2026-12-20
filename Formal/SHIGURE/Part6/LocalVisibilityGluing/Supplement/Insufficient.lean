import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Shared
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Certificate
import Mathlib.Algebra.Field.Basic

/-! # Reading the same first coordinate cannot determine the second

Example 20.27.

## Implementation notes

The candidate plane need not be finite and the field need not have a
chosen equality procedure. A single patch with no overlaps isolates
the local failure. The accepted Law values can be arbitrary because
local visibility tests every candidate, including rejected candidates.
-/

namespace SHIGURE.LocalVisibility.Supplement.Plane

universe u j
variable (K : Type u) (J : Type j)

/-- A single plane with no shared coordinate to compare. -/
def shared : Shared (fun _ : Unit => K × K) (fun _ : Empty => Unit) where
  left _ := ()
  right _ := ()
  first _ _ := ()
  second _ _ := ()

/-- Every publication in Example 20.27 reveals exactly the first coordinate. -/
abbrev firstReading : Publication (shared K) where
  localValue _ := K
  sharedValue _ := Unit
  r _ x := x.1
  u _ _ := ()

/-- The initial and every permitted additional reading are identical. -/
abbrev menu : Menu (shared K) J where
  initial := firstReading K
  extra _ := firstReading K

/-- The local evaluation asks for the second coordinate. -/
def evaluate (_ : Unit) (x : K × K) : K := x.2

/-- All publications satisfy the endpoint requirement. -/
theorem available : (menu K J).Available :=
  ⟨fun d => d.elim, fun _ d => d.elim⟩

variable [Field K] (ok : Unit → Set K)

/-- The pair `(0,0),(0,1)` witnesses the initial failure. -/
def failure : (menu K J).Failure (evaluate K) ok :=
  .inl ⟨(), ⟨((0, 0), (0, 1)), rfl, zero_ne_one⟩⟩

/-- Every permitted addition preserves this particular failure. -/
theorem unseparated (j : J) : ¬ (menu K J).Separates (failure K J ok) j :=
  fun h => h rfl

/-- Example 20.27. The mathematical separation set is empty over every field. -/
theorem empty_separator :
    {j | (menu K J).Separates (failure K J ok) j} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr (unseparated K J ok)

/-- The finite separation set is also empty when evaluated by (20.9). -/
theorem computed_empty [Fintype J] [DecidableEq K] :
    (menu K J).separators (failure K J ok) = ∅ :=
  ((menu K J).separators_empty_iff _).mpr (unseparated K J ok)

/-- Example 20.27. No public completion can suffice for this evaluation. -/
theorem impossible : ¬ ∃ s, (menu K J).Sufficient (evaluate K) ok s :=
  (menu K J).no_completion _ _ (failure K J ok) (unseparated K J ok)

/-- In particular the full finite list still fails. -/
theorem full_fails [Fintype J] :
    ¬ (menu K J).Sufficient (evaluate K) ok Finset.univ :=
  fun h => impossible K J ok ⟨_, h⟩

end SHIGURE.LocalVisibility.Supplement.Plane
