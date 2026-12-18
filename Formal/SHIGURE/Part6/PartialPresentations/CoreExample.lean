import Formal.SHIGURE.Part6.PartialPresentations.FiniteCompletion
import Formal.SHIGURE.Part6.PartialPresentations.LawExample

/-! # A finite inconsistent core on the carrier of Example 18.2

## Implementation notes

Theorem 18.3 tests records against a fixed background. We keep the
designation of zero from Example 18.2 and observe both values of `f(0)`
as records. Labels 0 and 2 record zero independently. A set of entries
alone would collapse them before the first deletion, so we use the
labelled family interface and visit 2 first. The search traverses every
world of the frame, including both assignments of its unused slot.
The two constant maps serve as explicit witnesses in the proofs.
-/

namespace SHIGURE.Observation.CoreExample

open LawExample

/-- Input lists for Theorem 18.3 (1) on the frame of Example 18.2. -/
def finiteData : frame.FiniteData :=
  let bits : Enumeration (Fin 2) := ⟨[0, 1], by decide⟩
  let single : Enumeration Unit := ⟨[()], by simp⟩
  let empty : Enumeration Empty := ⟨[], fun x => nomatch x⟩
  { carrier := fun _ => bits
    carrierEq := fun _ => inferInstance
    total := single
    totalEq := inferInstance
    relation := empty
    relationEq := inferInstance
    partialOp := empty
    partialOpEq := inferInstance
    quantity := single
    quantityEq := inferInstance
    slot := single
    slotEq := inferInstance
    value := fun _ => bits }

/-- Label 1 observes one, while 0 and its duplicate 2 both observe zero. -/
def family : Family frame (Fin 3) where
  background := {w | w.quantity () .empty = 0}
  entry i := entry (.known (if i = 1 then 1 else 0))

/-- Test removal of the duplicate before either original record. -/
def labels : Enumeration (Fin 3) := ⟨[2, 0, 1], by decide⟩

/-- The finite test of Theorem 18.3 requires only the background equality check. -/
def test : family.Test family.TableFailure :=
  family.finiteTest finiteData labels fun w => decEq (w.quantity () .empty) 0

/-- Read a selected observation at the designated input of Example 18.2. -/
private theorem matches_entry_iff (w : World frame) (i : Fin 3) :
    Entry.Matches w (family.entry i) ↔ w.total () zero = if i = 1 then 1 else 0 :=
  matches_iff w (.known (if i = 1 then 1 else 0))

/-- Characterize all inconsistent subpresentations for Theorem 18.3.
When only one value is recorded, its constant map realizes every active entry. -/
theorem inconsistent_iff (s : Finset (Fin 3)) :
    ¬ (family.select s).Comp.Nonempty ↔ 1 ∈ s ∧ (0 ∈ s ∨ 2 ∈ s) := by
  constructor
  · intro bad
    have h1 : 1 ∈ s := by
      by_contra h
      apply bad
      refine ⟨constant 0, (family.mem_select _ _).mpr ⟨rfl, fun i hi => ?_⟩⟩
      exact (matches_entry_iff _ _).mpr (if_neg (show i ≠ 1 from fun e => h (e ▸ hi))).symm
    refine ⟨h1, ?_⟩
    by_contra h
    apply bad
    refine ⟨constant 1, (family.mem_select _ _).mpr ⟨rfl, fun i hi => ?_⟩⟩
    have e : i = 1 := by
      have h0 : i ≠ 0 := fun e => h (.inl (e ▸ hi))
      have h2 : i ≠ 2 := fun e => h (.inr (e ▸ hi))
      omega
    exact (matches_entry_iff _ _).mpr (if_pos e).symm
  · rintro ⟨h1, hz⟩ ⟨w, hw⟩
    have he := ((family.mem_select _ _).mp hw).2
    have hone : w.total () zero = 1 := (matches_entry_iff w 1).mp (he 1 h1)
    have hzero : w.total () zero = 0 := by
      rcases hz with h | h
      · exact (matches_entry_iff w 0).mp (he 0 h)
      · exact (matches_entry_iff w 2).mp (he 2 h)
    exact (show (1 : Fin 2) ≠ 0 by decide) (hone.symm.trans hzero)

/-- The computed table decision detects exactly the conflicting observations. -/
theorem decision_eq_false_iff (s : Finset (Fin 3)) :
    @decide _ (test s).decision = false ↔ 1 ∈ s ∧ (0 ∈ s ∨ 2 ∈ s) :=
  decide_eq_false_iff_not.trans (inconsistent_iff s)

/-- The initial failure required by Theorem 18.3 follows from the records. -/
theorem inconsistent : ¬ (family.select labels.values.toFinset).Comp.Nonempty :=
  (inconsistent_iff _).mpr (by decide)

/-- Execute the deletion pass of Theorem 18.3 on the three labels. -/
def core : Finset (Fin 3) :=
  (Family.minimize test labels.values inconsistent).2.core

/-- Theorem 18.3 on this input gives a conflicting result with all proper
subpresentations realizable. -/
theorem core_minimal :
    ¬ (family.select core).Comp.Nonempty ∧
      ∀ t ⊂ core, (family.select t).Comp.Nonempty := by
  have h := Family.minimize_spec test labels.values inconsistent
  exact ⟨h.2.1, h.2.2.1⟩

/-- The first visit in Theorem 18.3 discards a redundant head permanently. -/
private theorem head_not_mem {ι : Type} [DecidableEq ι] {D : Family frame ι}
    {E : Finset ι → Type} (check : D.Test E) (i : ι) (xs : List ι) (s : Finset ι)
    (initial : D.Failure E s) (hi : i ∈ s)
    (bad : ¬ (D.select (s.erase i)).Comp.Nonempty) :
    i ∉ (Family.prune check (i :: xs) s initial).core := by
  rw [Family.prune, dif_pos hi]
  cases check (s.erase i) with
  | found x => exact (bad ⟨_, x.property⟩).elim
  | failed e hn =>
    exact fun h => Finset.notMem_erase i s
      ((Family.prune check xs (s.erase i) ⟨e, hn⟩).subset h)

/-- For the specified traversal, the duplicate is deleted and both original
records remain. -/
theorem core_eq : core = {0, 1} := by
  have h2 : 2 ∉ core :=
    head_not_mem test 2 [0, 1] labels.values.toFinset
      (Family.failureOf test _ inconsistent) (by decide) ((inconsistent_iff _).mpr (by decide))
  obtain ⟨h1, hz⟩ := (inconsistent_iff core).mp core_minimal.1
  have h0 := hz.resolve_right h2
  ext i
  have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl <;> simp [h0, h1, h2]

/-- Explicit completions after each possible single deletion from the result. -/
theorem deletion_witnesses :
    constant 1 ∈ (family.select (core.erase 0)).Comp ∧
    constant 0 ∈ (family.select (core.erase 1)).Comp := by
  rw [core_eq, family.mem_select, family.mem_select]
  simp only [matches_entry_iff]
  simp +contextual [family, constant]

end SHIGURE.Observation.CoreExample
