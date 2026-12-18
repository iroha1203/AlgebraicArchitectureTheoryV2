import Formal.SHIGURE.Part6.ObservationRevision.LinkedRecords
import Formal.SHIGURE.Part6.ObservationRevision.RetainedOperator
import Formal.SHIGURE.Part6.ObservationRevision.Doubling

/-! # The doubling example as a structural revision

## Implementation notes

The two constants name the coefficient and right-hand side. They
are integers. The separate Boolean slot records a provenance label
which does not occur in either arithmetic expression. In particular,
an observed right-hand side of 3 is a consistent observation of an
insoluble equation.
-/

namespace SHIGURE.Observation.DoublingRecords
open Smith Smith.Doubling Matrix

/-- A fixed integer carrier and one label slot. -/
abbrev frame : Frame LinkedRecords.sig := ⟨fun _ => ℤ, Set.univ, Unit, fun _ => Bool⟩

/-- Record one of the two nullary operation values. -/
def record (i : Bool) (a : ℤ) : Entry frame := .output (.total i) .empty (.known a)

/-- Retain only the coefficient. -/
def kept : Presentation frame := ⟨Set.univ, {record false 2}⟩

/-- Enter the right-hand side with the indicated label. -/
def side (b : ℤ) (l : Bool) : Presentation frame :=
  ⟨{w | w.slot () = l}, insert (record true b) kept.records⟩

/-- The common record suffices for the revision span. -/
theorem span (b c l k) : kept.Span (side b l) (side c k) :=
  ⟨⟨Set.subset_insert _ _, Set.subset_univ _⟩, ⟨Set.subset_insert _ _, Set.subset_univ _⟩⟩

/-- The scalar matrix read from the first table. -/
def op (w : World frame) : Mat ℤ 1 1 := Matrix.of fun _ _ => w.total false .empty

/-- The second table gives the right-hand side. -/
def rhs (w : World frame) : Fin 1 → ℤ := fun _ => w.total true .empty

/-- Interpret the constants with a freely chosen provenance label. -/
def world (a b : ℤ) (l : Bool) : World frame where
  total i _ := if i then b else a
  relation := fun i => nomatch i
  partialOp := fun i => nomatch i
  quantity := fun i => nomatch i
  slot := fun _ => l

/-- The graph of a nullary operation fixes the corresponding value. -/
theorem record_iff (w : World frame) (i a) :
    Entry.Matches w (record i a) ↔ w.total i .empty = a :=
  w.model.graph_total_iff _ _ _

/-- Observing 3 does not make the records contradictory. -/
theorem realizes (b l) : world 2 b l ∈ (side b l).Comp := by
  rw [Presentation.mem_comp]
  simp [side, kept, record_iff, world]

/-- The retained record fixes the operator independently of b. -/
theorem unique : op '' kept.Comp = {twice} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    have h := (record_iff w false 2).mp (((kept.mem_comp _).mp hw).2 _ rfl)
    exact Set.mem_singleton_iff.mpr (Matrix.ext fun _ _ => h)
  · exact Set.singleton_subset_iff.mpr
      ⟨_, (span 0 0 false false).subsets.1 (realizes 0 false), rfl⟩

/-- Removing the coefficient leaves room for a different operator. -/
theorem not_fixed :
    op '' (Presentation.mk (F := frame) Set.univ ∅).Comp ≠ {twice} := by
  intro he
  have h : world 0 2 false ∈ (Presentation.mk (F := frame) Set.univ ∅).Comp := by
    rw [Presentation.mem_comp]
    exact ⟨trivial, fun _ he => he.elim⟩
  have h0 : op (world 0 2 false) ∈ ({twice} : Set (Mat ℤ 1 1)) :=
    he ▸ (show op (world 0 2 false) ∈ op '' (Presentation.mk (F := frame) Set.univ ∅).Comp
      from ⟨_, h, rfl⟩)
  exact (by decide : (0 : ℤ) ≠ 2) (congrFun (congrFun (Set.eq_of_mem_singleton h0) 0) 0)

/-- The full solution test, with the form retained from the observation of 2. -/
theorem revised (b : ℤ) (x : Fin 1 → ℤ) :
    op (world 2 b true) *ᵥ x = rhs (world 2 b true) ↔
      form.Consistent (fun _ => b) ∧ ∃ t, x = form.solution (fun _ => b) t :=
  (span 2 b false true).all_solutions ⟨Set.Subset.rfl, Set.Subset.rfl⟩ unique form rhs
    (Or.inr (realizes b true)) x

/-- Changing just the label preserves the actual fiber for every b. -/
theorem relabel (b : ℤ) :
    {x | op (world 2 b false) *ᵥ x = rhs (world 2 b false)} =
    {x | op (world 2 b true) *ᵥ x = rhs (world 2 b true)} :=
  (span b b false true).labels_only ⟨Set.Subset.rfl, Set.Subset.rfl⟩ unique
    (realizes b false) (realizes b true) rhs rfl

end SHIGURE.Observation.DoublingRecords
