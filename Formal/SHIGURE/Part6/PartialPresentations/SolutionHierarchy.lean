import Formal.SHIGURE.Part6.PartialPresentations.SolutionQuantification
import Mathlib.Data.Set.Lattice

/-! # Local and common uniqueness (Proposition 18.11)

## Implementation notes

The general implications use arbitrary candidate sets and completion fibers.
A nonempty fiber lets us recover the candidate bound from membership in an
intersection. For an empty fiber the intersection would be the ambient type.
-/

namespace SHIGURE.Observation

universe u v

namespace Problem

variable {σ : Signature.{u}} {F : Frame σ} {P : Presentation F} {Y : Type v}
variable {L : Problem P Y}

/-- Proposition 18.11, G implies U. The global witness works at each completion. -/
theorem Global.locallyUnique (h : L.Global) : L.LocallyUnique := by
  obtain ⟨c, hc, hv⟩ := L.global_iff.mp h
  exact L.locallyUnique_iff.mpr fun w =>
    ⟨c, ⟨hc, (hv w c hc).mpr rfl⟩, fun d hd => (hv w d hd.1).mp hd.2⟩

/-- Proposition 18.11, U implies E by forgetting local uniqueness. -/
theorem LocallyUnique.everywhere (h : L.LocallyUnique) : L.Everywhere :=
  L.everywhere_iff.mpr fun w => (L.locallyUnique_iff.mp h w).exists

/-- Definition 18.10 API. One completion suffices to recover the common bound. -/
theorem mem_iInter_solutions_iff (L : Problem P Y) (hP : P.Comp.Nonempty) (c : Y) :
    c ∈ ⋂ w, L.solutions w ↔ c ∈ L.candidates ∧ ∀ w, L.valid w c := by
  obtain ⟨a, ha⟩ := hP
  simp only [Set.mem_iInter, mem_solutions]
  exact ⟨fun h => ⟨(h ⟨a, ha⟩).1, fun w => (h w).2⟩, fun h w => ⟨h.1, h.2 w⟩⟩

/-- Definition 18.10 API. On the stated nonempty fiber, Q tests the intersection. -/
theorem commonUnique_iff_iInter_eq_singleton (L : Problem P Y) (hP : P.Comp.Nonempty) :
    L.CommonUnique ↔ ∃ c, (⋂ w, L.solutions w) = {c} := by
  simp only [commonUnique_iff, Set.eq_singleton_iff_unique_mem, mem_iInter_solutions_iff L hP]
  rfl

/-- Proposition 18.11, G implies Q using a completion as in Definition 18.10. -/
theorem Global.commonUnique (h : L.Global) (hP : P.Comp.Nonempty) : L.CommonUnique := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨c, hc, hv⟩ := L.global_iff.mp h
  exact L.commonUnique_iff.mpr
    ⟨c, ⟨hc, fun w => (hv w c hc).mpr rfl⟩, fun d hd => (hv ⟨a, ha⟩ d hd.1).mp (hd.2 _)⟩

/-- Proposition 18.11. The common solution from Q identifies each local singleton
from U. Only the forward direction needs the nonempty fiber of Definition 18.10. -/
theorem global_iff_locallyUnique_and_commonUnique (L : Problem P Y) (hP : P.Comp.Nonempty) :
    L.Global ↔ L.LocallyUnique ∧ L.CommonUnique := by
  refine ⟨fun h => ⟨h.locallyUnique, h.commonUnique hP⟩, ?_⟩
  rintro ⟨hu, hq⟩
  obtain ⟨c, hc, hv⟩ := (L.commonUnique_iff.mp hq).exists
  refine L.global_iff.mpr ⟨c, hc, fun w d hd => ?_⟩
  exact ⟨fun h => (L.locallyUnique_iff.mp hu w).unique ⟨hd, h⟩ ⟨hc, hv w⟩,
    by rintro rfl; exact hv w⟩

end Problem

end SHIGURE.Observation
