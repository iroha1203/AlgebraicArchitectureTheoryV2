import Formal.SHIGURE.Part6.RepairObservation.Linear.Static

/-! # Sufficient observations under enlargement of corrections

Theorem 21.15, for arbitrary menus and arbitrary selected sets.

## Implementation notes

Compare two correction spaces with different types by inclusion of their
images in the same residual module. This is what adding columns preserves,
even when they are dependent. The right hand side stays fixed. We carry a
single soluble input to the larger scope, so the two kernel criteria apply
on the same fiber. Neither the cardinality of the menu nor that of the
input family enters this argument.
-/

namespace SHIGURE.Correction

open Query Query.Decision

variable {R V H H' Y : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module R H']
  [AddCommGroup Y] [Module R Y] (E : Correction R V H Y) (E' : Correction R V H' Y)
  (inc : E.D.range ≤ E'.D.range) (linear : E.B = E'.B) (base : E.b = E'.b)

include inc linear base in
/-- A witness for applying Theorem 21.4 at the larger scope is obtained
from the original soluble input, without any choice of a new input. -/
theorem solvable_of_range_le {v : V} (sol : E.Solvable v) : E'.Solvable v := by
  have eq : E.rhs v = E'.rhs v := congrArg₂ (· + ·) base (congrArg (· v) linear)
  rw [solvable_iff_mem, ← eq]
  exact inc sol

include inc linear in
/-- Theorem 21.15. Invisible directions for the residual class remain
invisible after enlargement. This part is independent of the constants. -/
theorem ker_direction_mono : E.direction.ker ≤ E'.direction.ker := by
  intro v hv
  rw [LinearMap.mem_ker, E'.direction_eq_zero, ← linear]
  exact inc ((E.direction_eq_zero v).mp hv)

variable {I J : Type*} [AddCommGroup I] [Module R I]
  {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
  (L : V →ₗ[R] I) (s : I) (q : ∀ j, V →ₗ[R] A j)
  {x : {v // L v = s}} (sol : E.Solvable x.val)

local notation "Q" => (ask (fun v => L v = s) q)

include inc linear base sol

/-- Theorem 21.15. Every set that determines the original decision
determines the decision for the enlarged correction image. -/
theorem decisions_subset :
    {t : Set J | Selects (observe Q t) (fun v => E.Decision v.val)} ⊆
      {t : Set J | Selects (observe Q t) (fun v => E'.Decision v.val)} := by
  have sol' := E.solvable_of_range_le E' inc linear base sol
  intro t h
  exact (E'.decides_iff q (known L s) sol' t).mpr
    (((E.decides_iff q (known L s) sol t).mp h).trans (E.ker_direction_mono E' inc linear))

/-- Theorem 21.15. The two sets of sufficient observations for
numerical answers agree even though the output types can differ. -/
theorem numerical_sets_eq :
    {t : Set J | Selects (observe Q t) (fun v => E.Valid v.val)} =
      {t : Set J | Selects (observe Q t) (fun v => E'.Valid v.val)} := by
  have sol' := E.solvable_of_range_le E' inc linear base sol
  ext t
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, E.corrects_iff q (known L s) sol,
    E'.corrects_iff q (known L s) sol', linear]

/-- Theorem 21.15. The comparison of all decision sets gives the
inequality of optimal adaptive worst lengths in the extended naturals. -/
theorem decision_count_anti :
    adaptiveCount Q (fun v => E'.Decision v.val) ≤
      adaptiveCount Q (fun v => E.Decision v.val) := by
  rw [← E'.decision_staticCount q (known L s), ← E.decision_staticCount q (known L s)]
  exact minCount_mono fun t ht =>
    E.decisions_subset E' inc linear base L s q sol (show (t : Set J) ∈ _ from ht)

/-- Theorem 21.15. The optimal adaptive cost of concrete output does
not change, including the case where no correct terminating rule exists. -/
theorem numerical_count_eq :
    adaptiveCount Q (fun v => E.Valid v.val) =
      adaptiveCount Q (fun v => E'.Valid v.val) := by
  have sol' := E.solvable_of_range_le E' inc linear base sol
  rw [E.numerical_count q (known L s) sol, E'.numerical_count q (known L s) sol', linear]

end SHIGURE.Correction
