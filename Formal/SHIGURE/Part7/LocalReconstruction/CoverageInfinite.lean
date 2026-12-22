import Formal.SHIGURE.Part7.LocalReconstruction.CoverageEntries
import Mathlib.Data.Fintype.EquivFin

/-! # Finite consistency does not supply totality (Section 19.6)

One shared slot is the value of a nullary operation in the natural
numbers. Source n rules out n as the output. Every finite fragment has
a genuine completion, and every slot assignment gives compatible answers
at all items. In the union all graph entries are false.

## Implementation notes

The obstruction of §19.6 requires an infinite output set. Choosing the natural numbers
lets each finite set of exclusions have an unused value. A finite set of outputs would
make the contradiction visible to a finite subfamily and would not test the global
totality condition.
-/

namespace SHIGURE.Reconstruction.Coverage.InfiniteExample

open Observation

/-- A nullary total symbol forces existence of an output even with no arguments. -/
abbrev signature : Signature.{0} where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[],()⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- The natural numbers give infinitely many possible values for the shared slot. -/
abbrev frame : Frame signature := ⟨fun _ => ℕ, Set.univ, Unit, fun _ => ℕ⟩

/-- Every source assigns the same typed name to the nullary value. -/
def name : Entry frame := .output (.total ()) .empty (.slot () rfl)

/-- The source indexed by a number explicitly denies its graph membership. -/
def exclusion (n : ℕ) : Entry frame := .graph (.total ()) .empty n (.known ⟨false⟩)

/-- Each source has exactly two entries. -/
def part (n : ℕ) : Observation.Presentation frame := ⟨Set.univ,{name,exclusion n}⟩

/-- The world at a chosen number interprets both the operation and its slot there. -/
def point (n : ℕ) : World frame where
  total _ _ := n
  relation r := Empty.elim r
  partialOp p := Empty.elim p
  quantity q := Empty.elim q
  slot _ := n

/-- The negative graph entry excludes exactly the stated value in the native model. -/
theorem exclusion_iff (w : World frame) (i : ℕ) :
    Entry.Matches w (exclusion i) ↔ w.total () .empty ≠ i := by
  change (w.model.Graph (.total ()) .empty i ↔ false = true) ↔ _
  simp [w.model.graph_total_iff]
  rfl

/-- A point solves an individual presentation exactly when its value avoids that exclusion. -/
theorem mem_part (a i : ℕ) : point a ∈ (part i).Comp ↔ a ≠ i := by
  refine ⟨fun h => (exclusion_iff (point a) i).mp (h.2 _ (Or.inr rfl)),fun h => ⟨trivial,?_⟩⟩
  rintro r (rfl | rfl)
  · exact ((point a).model.graph_total_iff _ _ _).mpr rfl
  · exact (exclusion_iff (point a) i).mpr h

/-- A real completion for every finite choice of sources. -/
theorem finite (s : Finset ℕ) : (union (fun i : s => part i.val)).Comp.Nonempty := by
  obtain ⟨m,hm⟩ := Infinite.exists_notMem_finset s
  exact ⟨point m,(mem_union _ _).mpr (fun i => (mem_part _ _).mpr fun e => hm (e ▸ i.property))⟩

/-- This also covers arbitrary finite selections of individual entries. -/
theorem finite_entries (s : Finset (Entry frame)) (hs : ∀ r ∈ s, r ∈ (union part).records) :
    (Observation.Presentation.mk (union part).background (↑s : Set (Entry frame))).Comp.Nonempty := by
  classical
  let f : s → ℕ := fun i => Classical.choose (hs i.val i.property)
  obtain ⟨w,hw⟩ := finite (s.attach.image f)
  refine ⟨w,fun _ => trivial,fun r hr => ?_⟩
  let i : s := ⟨r,hr⟩
  have h := (mem_union _ _).mp hw ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩
  exact h.2 r (Classical.choose_spec (hs r hr))

/-- The full union has no completion. -/
theorem empty : ¬ (union part).Comp.Nonempty := by
  rintro ⟨w,hw⟩
  have h := (mem_union _ _).mp hw (w.total () .empty)
  exact (exclusion_iff w _).mp (h.2 _ (Or.inr rfl)) rfl

variable (z : Names frame)

/-- The output report is the shared slot value, independently of the reporting index. -/
theorem output (i y : ℕ) :
    reports part z i (.output (.total ()) .empty) y ↔ z () = y := by
  simp [reports, part, name, exclusion, Item.record, resolve]

/-- An individual source supplies only its own negative graph entry. -/
theorem bit (i y : ℕ) (b : ULift Bool) :
    reports part z i (.graph (.total ()) .empty y) b ↔ y = i ∧ ⟨false⟩ = b := by
  simp [reports, part, name, exclusion, Item.record, resolve]

/-- The output and the candidate graph bits exhaust the observable items. -/
theorem items (k : Item frame) :
    k = .output (.total ()) .empty ∨ ∃ y, k = .graph (.total ()) .empty y := by
  cases k with
  | relation r _ => exact Empty.elim r
  | domain p _ => exact Empty.elim p
  | output o x =>
    cases o with
    | total f => cases f; rw [Assignment.eq_empty x]; exact Or.inl rfl
    | partialOp p | quantity p => exact Empty.elim p
  | graph o x y =>
    cases o with
    | total f => cases f; rw [Assignment.eq_empty x]; exact Or.inr ⟨_,rfl⟩
    | partialOp p | quantity p => exact Empty.elim p

/-- The issue is global totality, even with all items covered and all
shared occurrences in agreement. -/
theorem covered : Cover (reports part z) := by
  constructor
  · intro k _
    rcases items k with rfl | ⟨y,rfl⟩
    · exact ⟨_,0,(output z _ _).mpr rfl⟩
    · exact ⟨_,y,(bit z _ _ _).mpr ⟨rfl,rfl⟩⟩
  · intro i j k
    rcases items k with rfl | ⟨y,rfl⟩
    · exact fun _ _ p q => ((output z _ _).mp p).symm.trans ((output z _ _).mp q)
    · exact fun _ _ p q => ((bit z _ _ _).mp p).2.symm.trans ((bit z _ _ _).mp q).2

/-- Even with all items covered, no positive graph bit exists at the empty input. -/
theorem not_total : ¬ GraphPresentation.IsTotal
    (fun x y => Seen (reports part z) (.graph (.total ()) x y) ⟨true⟩) := by
  intro h
  obtain ⟨y,i,hy⟩ := h.2 .empty
  exact Bool.false_ne_true (congrArg ULift.down ((bit z i y _).mp hy).2)

end SHIGURE.Reconstruction.Coverage.InfiniteExample
