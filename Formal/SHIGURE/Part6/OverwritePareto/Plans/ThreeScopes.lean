import Formal.SHIGURE.Part6.OverwritePareto.Plans.Parallel
import Formal.SHIGURE.Part6.OverwritePareto.Plans.PhysicalField
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Static
import Mathlib.Tactic.FinCases

/-! # A two-input network realizing the three costs of §21.14

## Implementation notes

The shifts on the parallel edges are the two independent inputs, in
reverse order. Replacing just one edge therefore forces a reading of
the input at the other edge. Replacing both lets us use the same zero
array for every input. This gives three prescribed scopes on a single
network with a single menu of questions.
-/

namespace SHIGURE.Ariadne.Overwrite.TwoReadings

open Quiver Network Primitives SHIGURE.Overwrite.Pareto
open scoped SHIGURE.Ariadne.Overwrite
open Correction.Effective Query Query.Decision Matrix

variable (R : Type*) [Field R]

/-- All pairs of readings are possible before querying. -/
abbrev plane : Smith.System R 0 2 2 := ⟨0, 1, 0, 0⟩

/-- Every supplied vector is in the initial family. -/
theorem plane_mem (v : Fin 2 → R) : v ∈ domain (plane R) := by
  rw [plane, domain_unconstrained]
  exact ⟨v, by rw [one_mulVec, zero_add]⟩

/-- The first shift is the second coordinate and conversely. -/
def network : Primitives R (Fin 2 → R) (Fin 1 → R) Parallel.cells where
  M _ := LinearEquiv.refl R _
  t₀ := 0
  T := LinearMap.pi fun e => LinearMap.pi fun _ =>
    LinearMap.proj (if e = f then (1 : Fin 2) else 0)
  c₀ := 0
  C := 0

/-- The edge to overwrite when the answer must recover reading i. -/
def edge (i : Fin 2) : Edge Unit := if i = 0 then f else g

/-- Two singleton designations and one prescribing both edges. -/
def target : Option (Fin 2) → Finset (Edge Unit)
  | some i => {edge i}
  | none => both

/-- The column written in the singleton case. -/
def named (i : Fin 2) : ↥(target (some i)) := ⟨edge i, Finset.mem_singleton_self _⟩

/-- The parallel paths agree on every state exactly when their shifts agree. -/
theorem law_iff (K : Finset (Edge Unit)) (a : ↥K → Fin 1 → R) (v : Fin 2 → R) :
    (network R).Laws K a v ↔
      (network R).shiftsAfter K a v f = (network R).shiftsAfter K a v g := by
  change (∀ _ : Unit, ∀ x : Fin 1 → R, (0 + 0) + (x + (network R).shiftsAfter K a v f) =
    x + (network R).shiftsAfter K a v g) ↔ _
  constructor
  · intro h
    simpa only [zero_add] using h () 0
  · intro h _ x
    rw [h, zero_add, zero_add]

omit [Field R] in
/-- One coordinate determines the whole state. -/
private theorem coord_iff (u v : Fin 1 → R) : u = v ↔ u 0 = v 0 :=
  ⟨fun h => congrFun h 0, fun h => funext fun i => by rwa [Subsingleton.elim i 0]⟩

/-- A singleton answer is exactly the input on the untouched edge. -/
theorem one_iff (i : Fin 2) (v : Fin 2 → R) (a : ↥(target (some i)) → Fin 1 → R) :
    (network R).Laws (target (some i)) a v ↔ a (named i) 0 = v i := by
  rw [law_iff]
  fin_cases i
  · change (network R).shiftsAfter first a v f = (network R).shiftsAfter first a v g ↔ _
    rw [shiftsAfter_mem _ first a v f (by decide), shiftsAfter_out _ first a v g (by decide)]
    have hg : (network R).translations v g = (fun _ => v 0) := zero_add _
    rw [hg, coord_iff]
    rfl
  · change (network R).shiftsAfter second a v f = (network R).shiftsAfter second a v g ↔ _
    rw [shiftsAfter_out _ second a v f (by decide), shiftsAfter_mem _ second a v g (by decide)]
    have hf : (network R).translations v f = (fun _ => v 1) := zero_add _
    rw [hf, eq_comm, coord_iff]
    rfl

local notation "Q" => Correction.ask (domain (plane R)) (probes (1 : Smith.Mat R 2 2))
local notation "P" => (fun (s : Option (Fin 2)) (v : domain (plane R)) =>
  Primitives.Writes (network R) (target s) (Subtype.val v))

/-- Each query returns the corresponding input coordinate. -/
theorem reading (j : Fin 2) (v : domain (plane R)) : Q j v = v.val j := by
  rw [Correction.ask, probes_apply, one_mulVec]

/-- Equation (21.21) for either singleton. Omitting the reading in
question confuses zero with a unit vector. -/
theorem sufficient_one (i : Fin 2) (t : Finset (Fin 2)) :
    Selects (observe Q t) (P (some i)) ↔ i ∈ t := by
  rw [selects_iff_common]
  constructor
  · intro h
    by_contra hn
    let x : domain (plane R) := ⟨0, plane_mem R 0⟩
    let y : domain (plane R) := ⟨Pi.single i 1, plane_mem R _⟩
    have e : observe Q t x = observe Q t y := observe_eq_iff.mpr fun j hj => by
      rw [reading, reading]
      change (0 : R) = (Pi.single i 1 : Fin 2 → R) j
      rw [Pi.single_eq_of_ne (show j ≠ i from fun he => hn (he ▸ hj))]
    obtain ⟨z, hz⟩ := h x
    cases z with
    | none =>
      exact ((network R).writes_none _ _ |>.mp (hz x rfl)) ⟨0, (one_iff R i 0 _).mpr rfl⟩
    | some a =>
      have ha := (one_iff R i x.val a).mp (((network R).writes_some _ _ a).mp (hz x rfl))
      have hb := (one_iff R i y.val a).mp (((network R).writes_some _ _ a).mp (hz y e))
      have hxy : (0 : R) = (Pi.single i 1 : Fin 2 → R) i := ha.symm.trans hb
      rw [Pi.single_eq_same] at hxy
      exact zero_ne_one hxy
  · intro hi x
    refine ⟨some (fun _ _ => x.val i), fun y e => ((network R).writes_some _ _ _).mpr ?_⟩
    apply (one_iff R i y.val _).mpr
    have h := observe_eq_iff.mp e i hi
    rwa [reading, reading] at h

/-- Setting both shifts to zero works without any queries. -/
theorem sufficient_both (t : Finset (Fin 2)) : Selects (observe Q t) (P none) := by
  refine ⟨fun _ => some 0, fun x => ((network R).writes_some both _ _).mpr ?_⟩
  rw [law_iff, shiftsAfter_mem _ both _ _ f (by decide), shiftsAfter_mem _ both _ _ g (by decide)]
  rfl

end SHIGURE.Ariadne.Overwrite.TwoReadings
