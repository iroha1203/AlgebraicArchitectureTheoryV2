import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Decoders
import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Algorithm

/-! # Searching an ordered table of schedules with a decoder oracle

## Implementation notes

The same ordering of finite subsets used in the direct enumeration
algorithm of Proposition 21.9(5) applies to matrix-based procedures.
A single pass retains the decoder at the first successful list. The
comparison with Boolean search proves minimality without evaluating
that decoder or comparing functions for equality.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [DecidableEq J]

/-- Proposition 21.9 and Theorem 21.25. Stop at the first constructed decoder,
saving the exact list of questions which it accepts. -/
def schedule (oracle : Decoder A Z) (cols : List J) :
    Option (List J × (History A → Option Z)) :=
  (orders cols).findSome? fun js => (oracle js).map (fun d => (js, d))

variable {q : ∀ j, U → A j} {valid : U → Z → Prop} {oracle : Decoder A Z}
  {cols js : List J} {d : History A → Option Z}

/-- When the search is exhausted, all the candidate lists were rejected. -/
theorem schedule_none_iff :
    schedule oracle cols = none ↔ ∀ js ∈ orders cols, oracle js = none := by
  simp only [schedule, List.findSome?_eq_none_iff, Option.map_eq_none_iff]

/-- The stored decoder belongs to the first list at which the oracle
returns a value. This test itself needs only the option tag. -/
theorem schedule_some (e : schedule oracle cols = some (js, d)) :
    (orders cols).find? (fun ks => (oracle ks).isSome) = some js ∧
      oracle js = some d := by
  rw [schedule, List.findSome?_eq_some_iff] at e
  obtain ⟨ls, ks, rs, parts, out, fail⟩ := e
  obtain ⟨d', ok, eq⟩ := Option.map_eq_some_iff.mp out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  refine ⟨List.find?_eq_some_iff_append.mpr
    ⟨Option.isSome_iff_exists.mpr ⟨_, ok⟩, ls, rs, parts, ?_⟩, ok⟩
  intro l hl
  have h := Option.map_eq_none_iff.mp (fail l hl)
  rw [h]
  rfl

/-- Completeness of ordered search over a table covering the query type. -/
theorem Decodes.schedule_none_iff (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols) :
    schedule oracle cols = none ↔ ¬ ∃ t : Finset J, Selects (observe q (t : Set J)) valid := by
  rw [Enumeration.schedule_none_iff]
  constructor
  · rintro bad ⟨t, sel⟩
    obtain ⟨ks, mem, rfl⟩ := exists_order columns t
    exact (h.none_iff ks).mp (bad ks mem) sel
  · exact fun bad ks _ => (h.none_iff ks).mpr fun sel => bad ⟨_, sel⟩

/-- Proposition 21.9 and Theorem 21.25. The generated schedule visits
distinct questions and no smaller sufficient set exists. -/
theorem Decodes.schedule_minimum (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols)
    (e : schedule oracle cols = some (js, d)) :
    js.Nodup ∧ Selects (observe q (js.toFinset : Set J)) valid ∧
      ∀ t : Finset J, Selects (observe q (t : Set J)) valid → js.length ≤ t.card := by
  obtain ⟨first, ok⟩ := schedule_some e
  refine ⟨nodup_of_mem_orders (List.mem_of_find?_eq_some first),
    (h.some_iff js).mp ⟨_, ok⟩, fun t sel => ?_⟩
  obtain ⟨ks, mem, rfl⟩ := exists_order columns t
  rw [List.toFinset_card_of_nodup (nodup_of_mem_orders mem)]
  exact first_le (ordered cols) first mem ((h.isSome_iff ks).mpr sel)

end SHIGURE.Query.Enumeration
