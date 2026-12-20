import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Generated
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Count

/-! # Optimal query counts of generated procedures

## Implementation notes

The general decoder constructor from Proposition 21.9 and Theorem
21.25 optimizes the static query count. Theorems 21.6 and 21.23 supply
the separate equality with the adaptive optimum for those equations.
For empty input the selected schedule is necessarily empty. This makes
its length equal to the supremum over actual runs even in that case.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [DecidableEq J]

/-- Compute the optimal count, with infinity when no procedure exists. -/
def generatedCount (oracle : Decoder A Z) (cols : List J) : ℕ∞ :=
  match generate oracle cols with
  | none => ⊤
  | some (js, _) => js.length

variable {q : ∀ j, U → A j} {valid : U → Z → Prop} {oracle : Decoder A Z}
  {cols js : List J} {r : Rule A Z}

/-- The successful schedule attains the minimum cardinality over all
sufficient finite sets, including any alternative ordering. -/
theorem Decodes.static_eq (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols)
    (e : generate oracle cols = some (js, r)) : staticCount q valid = js.length := by
  obtain ⟨nodup, sel, least⟩ := h.minimum columns e
  unfold staticCount
  apply le_antisymm
  · rw [← List.toFinset_card_of_nodup nodup]
    exact minCount_le sel
  · exact le_minCount fun t ht => ENat.coe_le_coe.mpr (least t ht)

/-- Every actual run of the generated rule has the reported length.
This is its worst count even on an empty input domain. -/
theorem Decodes.worst_eq (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols)
    (e : generate oracle cols = some (js, r)) : worstCount q r = js.length := by
  apply le_antisymm
  · apply worstCount_le_iff.mpr
    intro x ks z run
    obtain ⟨_, same, _, _⟩ := h.runs e x
    rw [(run.unique same).1]
  · cases isEmpty_or_nonempty U with
    | inl empty =>
      have sel : Selects (observe q ((∅ : Finset J) : Set J)) valid :=
        (selects_iff_common _ _).mpr fun x => (empty.false x).elim
      have le := (h.minimum columns e).2.2 ∅ sel
      rw [Nat.eq_zero_of_le_zero le]
      exact bot_le
    | inr inputs =>
      obtain ⟨x⟩ := inputs
      obtain ⟨_, run, _, _⟩ := h.runs e x
      exact run.length_le_worstCount

/-- The negative result is equivalent to infinite static count. -/
theorem Decodes.none_iff_top (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols) :
    generate oracle cols = none ↔ staticCount q valid = ⊤ :=
  (h.none_iff_no_set columns).trans minCount_eq_top_iff.symm

/-- On failure, even unrestricted adaptive procedures have infinite
optimal count. The absence of a correct rule alone implies this fact. -/
theorem Decodes.adaptive_top (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols)
    (e : generate oracle cols = none) : adaptiveCount q valid = ⊤ :=
  adaptive_eq_top_of_no_correct ((h.failure_iff columns).mp e) (fun js => (js.length : ℕ∞))

/-- Exact equality of the computable answer with the mathematical
minimum in both branches of the algorithm. -/
theorem Decodes.generatedCount_eq (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols) :
    generatedCount oracle cols = staticCount q valid := by
  unfold generatedCount
  cases e : generate oracle cols with
  | none => exact ((h.none_iff_top columns).mp e).symm
  | some p => exact (h.static_eq columns e).symm

/-- Proposition 21.9 and Theorem 21.25. Given the static and adaptive
count equality for the appropriate linear problem, the returned rule
attains the adaptive optimum and beats or ties every correct competitor. -/
theorem Decodes.optimal (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols)
    (e : generate oracle cols = some (js, r))
    (eq : staticCount q valid = adaptiveCount q valid) :
    worstCount q r = adaptiveCount q valid ∧
      ∀ r', Correct q valid r' → worstCount q r ≤ worstCount q r' := by
  have opt := (h.worst_eq columns e).trans ((h.static_eq columns e).symm.trans eq)
  exact ⟨opt, fun _ h' => opt.le.trans h'.adaptiveCount_le⟩

end SHIGURE.Query.Enumeration
