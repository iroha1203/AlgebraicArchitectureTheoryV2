import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Solve
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Shared

/-! # One shared publication resolving both kinds of failure

A finite table example for Setting 20.24 and Theorem 20.25.

## Implementation notes

Two Boolean patches share one Boolean coordinate. The evaluation is
that coordinate, and both values are accepted. An initially constant
publication fails both requirements. Publishing the shared coordinate
once reveals the evaluation at each endpoint and makes comparison exact.
-/

namespace SHIGURE.LocalVisibility.Supplement.Examples

open scoped NNRat

/-- Two endpoints share one coordinate via the identity restrictions. -/
abbrev shared : Shared (fun _ : Bool => Bool) (fun _ : Unit => Bool) where
  left _ := false
  right _ := true
  first _ := id
  second _ := id

/-- The initial readings cannot distinguish any inputs. -/
abbrev silent : Publication shared where
  localValue _ := Unit
  sharedValue _ := Unit
  r _ _ := ()
  u _ _ := ()

/-- The single shared reading and its two endpoint copies. -/
abbrev sharedBit : Publication shared where
  localValue _ := Bool
  sharedValue _ := Bool
  r _ := id
  u _ := id

/-- The candidate list has one index while three output positions change. -/
abbrev menu : Menu shared Unit where
  initial := silent
  extra _ := sharedBit

/-- The shared observation can be obtained at both patches. -/
theorem available : menu.Available :=
  ⟨fun _ => ⟨id, id, rfl, rfl⟩, fun _ _ => ⟨id, id, rfl, rfl⟩⟩

/-- The full local evaluation. -/
abbrev eval (_ : Bool) (x : Bool) : Bool := x

/-- All local candidates are accepted. -/
abbrev ok (_ : Bool) : Set Bool := Set.univ

/-- The complete internal tables of both patches. -/
def table : Table (fun _ : Bool => Bool) where
  patches := [false, true]
  cover := by decide
  rows _ := [false, true]
  complete := by decide

/-- An initial local pair with unequal evaluations. -/
def pair : menu.BadPair eval :=
  ⟨false, ⟨(false, true), rfl, Bool.false_ne_true⟩⟩

/-- The tuple with unequal endpoint values initially passes the public test. -/
def tuple : menu.BadFamily eval ok :=
  ⟨fun i => ⟨i, Set.mem_univ i⟩, fun _ => rfl, fun h => Bool.false_ne_true (h ())⟩

/-- A single index hits both separation sets in (20.9). -/
theorem hits_both :
    () ∈ menu.separators (e := eval) (ok := ok) (.inl pair) ∧
    () ∈ menu.separators (e := eval) (ok := ok) (.inr tuple) := by
  rw [Menu.mem_separators, Menu.mem_separators]
  exact ⟨Bool.false_ne_true, ⟨(), Bool.false_ne_true⟩⟩

/-- The single additional reading is necessary and sufficient. -/
theorem sufficient_iff (s : Finset Unit) : menu.Sufficient eval ok s ↔ () ∈ s := by
  rw [Menu.sufficient_iff_separates]
  constructor
  · intro h
    obtain ⟨j, hj, _⟩ := h (.inl pair)
    exact hj
  · intro h b
    refine ⟨(), h, ?_⟩
    cases b with
    | inl p => exact p.2.property.2
    | inr x => exact ⟨(), fun he => x.property.2 (fun _ => he)⟩

/-- Both algorithms buy this one shared publication and charge it just once. -/
theorem table_result (c : Unit → ℚ≥0) :
    ∃ a, menu.solveTable eval ok table [()] (fun _ => by simp) c = .inl a ∧
      a.reduced = {()} ∧ a.least = {()} ∧ cost c a.least = c () := by
  have eq : ∀ s, menu.Sufficient eval ok s → s = {()} := by
    intro s hs
    ext j
    exact iff_of_true ((sufficient_iff s).mp hs) (Finset.mem_singleton_self _)
  obtain ⟨a, ha⟩ := (menu.solveTable_success_iff eval ok table [()] (fun _ => by simp) c).mpr
    ⟨{()}, (sufficient_iff _).mpr (Finset.mem_singleton_self _)⟩
  have hl := eq _ a.optimal.sufficient
  exact ⟨a, ha, eq _ a.minimal.1, hl, by rw [hl, cost, Finset.sum_singleton]⟩

end SHIGURE.LocalVisibility.Supplement.Examples
