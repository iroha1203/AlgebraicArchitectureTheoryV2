import Formal.SHIGURE.Part6.ObservationRevision.Revision
import Formal.SHIGURE.Part6.ObservationRevision.Endpoints
import Formal.SHIGURE.Part6.PartialPresentations.Supervaluation

/-! # The two presentations of Example 19.5

## Implementation notes

Slots 0, 1 and 2 stand for ξ, η and ζ. Record the output of the first
constant under both ξ and η. Its functionality forces equality. The
second constant records ζ independently. Changing the known value of
the first constant models replacement, whereas retaining both known
values gives a genuinely inconsistent addition.
-/

namespace SHIGURE.Observation.LinkedRecords
open Revision

/-- Two nullary total operations. -/
abbrev sig : Signature.{0} where
  SortType := Unit
  Total := Bool
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity := fun _ => ⟨[], ()⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- The three slots and both outputs have values zero and one. -/
abbrev frame : Frame sig := ⟨fun _ => Fin 2, Set.univ, Fin 3, fun _ => Fin 2⟩

/-- A record on either constant. -/
def record (i : Bool) (y : Source frame (Fin 2)) : Entry frame := .output (.total i) .empty y

/-- The three retained records, including the independent observation. -/
def retained : Presentation frame :=
  ⟨Set.univ, {record false (.slot 0 rfl), record false (.slot 1 rfl),
    record true (.slot 2 rfl)}⟩

/-- Prescribe ξ by recording the known value of its operation. -/
def side (b : Fin 2) : Presentation frame :=
  ⟨Set.univ, insert (record false (.known b)) retained.records⟩

/-- The common records form the middle presentation, not the union. -/
theorem span : retained.Span (side 0) (side 1) :=
  ⟨⟨Set.subset_insert _ _, Set.Subset.rfl⟩, ⟨Set.subset_insert _ _, Set.Subset.rfl⟩⟩

/-- The observation test is the graph test of the original operation. -/
theorem record_iff (w : World frame) (i y) :
    Entry.Matches w (record i y) ↔ w.total i .empty = y.read w :=
  w.model.graph_total_iff _ _ _

/-- Keep the full information about the two tables when passing to coordinates. -/
theorem mem_side (b) (w : World frame) :
    w ∈ (side b).Comp ↔ w.total false .empty = b ∧ w.total false .empty = w.slot 0 ∧
      w.total false .empty = w.slot 1 ∧ w.total true .empty = w.slot 2 := by
  rw [Presentation.mem_comp]
  simp [side, retained, record_iff, Source.read]

/-- The support of the shared output constraint joins the two slot names. -/
def link : Constraint (fun _ : Fin 3 => Fin 2) where
  support := {0, 1}
  test x := x 0 = x 1

/-- The equality only reads the two linked coordinates. -/
theorem link_local : DependsOn link.test link.support :=
  fun {_ _} h => congrArg₂ Eq (h 0 (Or.inl rfl)) (h 1 (Or.inr rfl))

/-- Only the direct prescription changes between the two sides. -/
def system (b : Fin 2) : Endpoint (fun _ : Fin 3 => Fin 2) :=
  ⟨{link}, fun i => if i = 0 then some b else none⟩

/-- Each rule used by the replacement has the promised support. -/
theorem system_local (b) : (system b).Local := by
  rintro c (hc : c = link)
  subst c
  exact link_local

/-- The common equality and the changing record in primitive coordinates. -/
theorem mem_system (b) (x) :
    x ∈ (system b).solutions ↔ x 0 = x 1 ∧ x 0 = b := by
  rw [Endpoint.mem_solutions]
  simp only [system, Set.mem_singleton_iff, forall_eq]
  refine and_congr_right' ⟨fun h => h 0 b rfl, ?_⟩
  intro hx i y h
  split at h
  · subst i
    exact hx.trans (Option.some.inj h)
  · contradiction

/-- Realize a coordinate vector by setting the two constant tables. -/
def world (x : Fin 3 → Fin 2) : World frame where
  total i _ := if i then x 2 else x 0
  relation := fun i => nomatch i
  partialOp := fun i => nomatch i
  quantity := fun i => nomatch i
  slot := x

/-- The endpoint has exactly the coordinate vectors of structural completions. -/
theorem image_eq (b) : World.slot '' (side b).Comp = (system b).solutions := by
  ext x
  rw [mem_system]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h, hx, hy, _⟩ := (mem_side b w).mp hw
    exact ⟨hx.symm.trans hy, hx.symm.trans h⟩
  · rintro ⟨he, hx⟩
    exact ⟨world x, (mem_side _ _).mpr ⟨hx, rfl, he, rfl⟩, rfl⟩

/-- In particular every choice of ζ is possible on either side. -/
theorem realizes (b z : Fin 2) :
    world (fun i => if i = 2 then z else b) ∈ (side b).Comp :=
  (mem_side _ _).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- Replacing the known value does not extend the old presentation. -/
theorem not_adds : ¬ (side 0).Adds (side 1) := by
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) ((mem_side _ _).mp (h.subset (realizes 1 0))).1

/-- The test uses η only. Its definite truth changes with the prescription of ξ. -/
theorem flip :
    value (side 0).Comp (fun w => w.slot 1 = 0) = some .yes ∧
    value (side 1).Comp (fun w => w.slot 1 = 0) = some .no := by
  have he (b w) (hw : w ∈ (side b).Comp) : w.slot 1 = b := by
    obtain ⟨h, _, hy, _⟩ := (mem_side b w).mp hw
    exact hy.symm.trans h
  exact ⟨(value_yes ⟨_, realizes 0 0⟩ _).mpr (he 0),
    (value_no ⟨_, realizes 1 0⟩ _).mpr fun w hw => by rw [he 1 w hw]; decide⟩

end SHIGURE.Observation.LinkedRecords
