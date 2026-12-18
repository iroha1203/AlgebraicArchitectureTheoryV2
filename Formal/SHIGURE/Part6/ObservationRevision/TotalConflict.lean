import Formal.SHIGURE.Part6.ObservationRevision.Sources

/-! # Arbitrarily large minimal conflicts from totality (Theorem 19.9)

## Implementation notes

A nullary operation has exactly one input. Each source excludes
one graph entry at that input. Its output sort may even be empty,
in which case there is no total interpretation and the empty set
of sources is already a minimal conflict.
-/

namespace SHIGURE.Observation.TotalConflict

/-- One constant with no other operations or relations. -/
abbrev sig : Signature.{0} where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity := fun _ => ⟨[], ()⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- The finite output sort with n elements. -/
abbrev frame (n : ℕ) : Frame sig :=
  ⟨fun _ => Fin n, Set.univ, Empty, Empty.elim⟩

/-- Source i asserts the absence of output i from the graph. -/
def data (n : ℕ) : Sources (frame n) (Fin n) where
  background := Set.univ
  Name _ := Unit
  identify i _ := .graph (.total ()) .empty i
  records _ := [⟨(), .known ⟨false⟩⟩]

variable {n : ℕ}

/-- Interpret the operation by one of the remaining outputs. -/
def chooseOutput (a : Fin n) : World (frame n) where
  total _ _ := a
  relation := fun i => nomatch i
  partialOp := fun i => nomatch i
  quantity := fun i => nomatch i
  slot := fun i => nomatch i

/-- No Law is imposed. The graph is the graph of an actual function. -/
theorem mem_iff (J : Set (Fin n)) (w : World (frame n)) :
    w ∈ ((data n).join J).Comp ↔ w.total () .empty ∉ J := by
  rw [Sources.mem_join]
  have he (i : Fin n) : (data n).entries i =
      [.graph (.total ()) .empty i (.known ⟨false⟩)] := rfl
  simp only [he, List.mem_singleton, forall_eq]
  have ht (i : Fin n) :
      Entry.Matches w (.graph (.total ()) .empty i (.known ⟨false⟩)) ↔
        w.total () .empty ≠ i := by
    change (w.model.Graph (.total ()) .empty i ↔ false = true) ↔ _
    simp [w.model.graph_total_iff]
    rfl
  exact ⟨fun h hin => (ht _).mp (h.2 _ hin) rfl,
    fun h => ⟨trivial, fun i hi => (ht i).mpr fun e => h (e.symm ▸ hi)⟩⟩

/-- The unique conflicting selection contains every source. -/
theorem conflict_iff (J : Set (Fin n)) :
    ¬ ((data n).join J).Comp.Nonempty ↔ J = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro a
    by_contra ha
    exact h ⟨chooseOutput a, (mem_iff _ _).mpr ha⟩
  · rintro rfl ⟨w, hw⟩
    exact (mem_iff _ w).mp hw trivial

/-- The n-source conflict is inclusion-minimal. -/
theorem minimal (n : ℕ) :
    Minimal (fun J => ¬ ((data n).join J).Comp.Nonempty) Set.univ :=
  ⟨(conflict_iff _).mpr rfl, fun J h _ => (conflict_iff J).mp h |>.symm.subset⟩

/-- Every pair passes, while the three sources together fail. -/
theorem three :
    (∀ a b, ((data 3).join {a, b}).Comp.Nonempty) ∧
    ¬ ((data 3).join Set.univ).Comp.Nonempty := by
  refine ⟨fun a b => ?_, (conflict_iff _).mpr rfl⟩
  have h : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, ha, hb⟩ := h a b
  exact ⟨chooseOutput c, (mem_iff _ _).mpr (show c ∉ ({a, b} : Set (Fin 3)) by simp [ha, hb])⟩

end SHIGURE.Observation.TotalConflict
