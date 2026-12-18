import Formal.SHIGURE.Part6.ObservationRevision.FiniteCone
import Formal.SHIGURE.Part6.ObservationRevision.Endpoints

/-! # From a finite revision log to its cone (Setting 19.3)

## Implementation notes

A log lists supports of changed constraints separately from the whole
support family. Distinct tests with the same support may be changed,
so taking a difference of the two sets of supports would be incorrect.
The algorithm compares optional prescriptions directly. It never tries
to decide extensional equality of predicates. With an explicit seed
the simpler computation `finiteCone` also works without value equality.
-/

namespace SHIGURE.Observation.Revision.Endpoint

universe u v
variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (X i)]
variable (P Q : Endpoint X) (changed all : Finset (Finset ι))

/-- Collect directly changed coordinates and every entry in a changed support. -/
def seed : Finset ι :=
  (Finset.univ.filter fun i => P.specified i ≠ Q.specified i) ∪ changed.biUnion id

/-- A faithful list of changed supports gives exactly the semantic seed. -/
theorem coe_seed (hc : finiteEdges changed =
    Constraint.support '' {c | ¬ (c ∈ P.rules ↔ c ∈ Q.rules)}) :
    (P.seed Q changed : Set ι) = P.delta Q := by
  ext i
  rw [mem_delta]
  simp only [seed, Finset.mem_coe, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨s, hs, hi⟩
    obtain ⟨c, ha, he⟩ := hc.subset (mem_finiteEdges.mpr ⟨s, hs, rfl⟩)
    exact ⟨c, ha, he.symm ▸ (show i ∈ (s : Set ι) from hi)⟩
  · rintro ⟨c, ha, hi⟩
    obtain ⟨s, hs, he⟩ := mem_finiteEdges.mp (hc.symm.subset ⟨c, ha, rfl⟩)
    exact ⟨s, hs, he.symm.subset hi⟩

/-- Run the closure for at most the number of coordinates. -/
def compute : Finset ι := finiteCone all (P.seed Q changed)

/-- Correctness of the finite computation against the least closed set of (19.2). -/
theorem compute_eq (hc : finiteEdges changed =
    Constraint.support '' {c | ¬ (c ∈ P.rules ↔ c ∈ Q.rules)})
    (ha : finiteEdges all = P.edges Q) :
    (P.compute Q changed all : Set ι) = P.region Q := by
  rw [compute, coe_finiteCone, ha, P.coe_seed Q changed hc]
  rfl

end SHIGURE.Observation.Revision.Endpoint
