import Formal.SHIGURE.Part6.ObservationRevision.Sources
import Formal.SHIGURE.Part6.PartialPresentations.SubsetSearch
import Mathlib.Order.Minimal

/-! # Enumerating minimal source conflicts (Theorem 19.9)

## Implementation notes

The finite indices of Definition 19.8 are given by a complete enumeration
with decidable equality. We use `Enumeration.passing` so that the search also
visits the empty set, which is a conflict if the background is inconsistent.
Testing each single deletion avoids a second search over all proper subsets.
Equation (19.1) makes this reduction valid for inclusion minimality among
arbitrary sets of sources. Repetitions in the enumeration can repeat results.
-/

namespace SHIGURE.Observation.Sources

universe u v
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v}
variable (D : Sources F ι) [DecidableEq ι]

/-- The deletion criterion of Theorem 19.9. The shared background in
Definition 19.8 makes inconsistency persist under addition of sources. -/
theorem minimal_conflict_iff (s : Finset ι) :
    Minimal (fun J : Set ι => ¬ (D.join J).Comp.Nonempty) (s : Set ι) ↔
      ¬ (D.join s).Comp.Nonempty ∧ ∀ i ∈ s, (D.join (s.erase i)).Comp.Nonempty := by
  rw [Set.minimal_iff_forall_diff_singleton]
  · simp only [Finset.mem_coe, Finset.coe_erase, not_not]
  · exact fun _ _ h hsub hx => h (hx.mono (D.adds hsub).subset)

variable (e : Enumeration ι) (test : ∀ s : Finset ι, Decidable (D.join s).Comp.Nonempty)

/-- Decide minimality of one candidate using the completion tests assumed
in Theorem 19.9, with equality of source indices for finite deletion. -/
def decideMinimalConflict (s : Finset ι) :
    Decidable (Minimal (fun J : Set ι => ¬ (D.join J).Comp.Nonempty) (s : Set ι)) :=
  letI := test
  decidable_of_iff _ (D.minimal_conflict_iff s).symm

/-- Theorem 19.9. Enumerate every inclusion-minimal conflict using the
finite source enumeration and the completion test for each selection. -/
def conflicts : List (Finset ι) :=
  e.passing (P := Minimal (fun J : Set ι => ¬ (D.join J).Comp.Nonempty))
    (D.decideMinimalConflict test)

/-- Soundness and completeness of the finite search in Theorem 19.9.
The enumeration covers all sources and the tests decide joint completion. -/
theorem mem_conflicts (s : Finset ι) :
    s ∈ D.conflicts e test ↔ Minimal (fun J : Set ι => ¬ (D.join J).Comp.Nonempty) (s : Set ι) :=
  e.mem_passing (P := Minimal (fun J : Set ι => ¬ (D.join J).Comp.Nonempty))
    (D.decideMinimalConflict test) s

end SHIGURE.Observation.Sources
