import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic

/-! # Named connections, simultaneous changes and cut peaks (Appendix E.2)

## Implementation notes

An active name belongs to the subtype `G.edgeSet`, so it counts a single undirected edge.
The Boolean indicators read the two primitive bits directly. A move records the new block
and the whole replacement set of names. Keeping just the blocks would lose paths with
redundant connections. The input state determines the result of a move, so a list of these
records retains all intermediate states without redundant endpoint equalities.
-/

namespace SHIGURE.NamedConnectionMigration

open Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Setting E.3. The current phase-one vertices and the currently active names. -/
abbrev State := Finset V × Finset G.edgeSet

/-- Setting E.3. The additional phase-one vertices and the new active names. -/
abbrev Move := Finset V × Finset G.edgeSet

/-- Both fields start empty in Setting E.3. -/
def start : State G := (∅, ∅)

/-- The final state has no active names, including when the vertex type is empty. -/
def finish [Fintype V] : State G := (univ, ∅)

/-- Setting E.3 counts all active names at the given state. -/
def resource (x : State G) : ℕ := x.2.card

/-- Setting E.3 counts changed vertices and allows simultaneous connection updates. -/
def width (e : Move G) : ℕ := e.1.card

variable [DecidableEq V]

/-- The two primitive indicators of Setting E.3 use the same membership test. -/
def bit {α : Type u} [DecidableEq α] (S : Finset α) (x : α) : Bool := decide (x ∈ S)

/-- Setting E.3 imposes phase equality exactly along edges without an active name. -/
def Law (x : State G) : Prop :=
  ∀ (u v : V) (h : G.Adj u v), bit x.2 ⟨s(u,v), h⟩ = false → bit x.1 u = bit x.1 v

/-- Setting E.3 replaces all connections at the same time as the vertex update. -/
def advance (x : State G) (e : Move G) : State G := (x.1 ∪ e.1, e.2)

/-- Setting E.3 requires the primitive Law at both ends of a step of width at most `w`. -/
def Step (w : ℕ) (x : State G) (e : Move G) : Prop :=
  e.1.Nonempty ∧ width G e ≤ w ∧ Disjoint x.1 e.1 ∧ Law G x ∧ Law G (advance G x e)

variable [Fintype V]

/-- A path from the supplied state to the final state. Theorem E.4 starts at `start G`. -/
def Run (w : ℕ) : State G → List (Move G) → Prop
  | x, [] => x = finish G
  | x, e :: es => Step G w x e ∧ Run w (advance G x e) es

/-- Theorem E.4, ordered partition of the vertices still outside `M`. -/
def Partition (w : ℕ) : Finset V → List (Finset V) → Prop
  | M, [] => M = univ
  | M, B :: Bs => B.Nonempty ∧ B.card ≤ w ∧ Disjoint M B ∧ Partition w (M ∪ B) Bs

section Examples

/-- The two-vertex path can pass through opposite phases using the edge name. -/
theorem two_vertex_law :
    Law (⊤ : SimpleGraph Bool) ({false}, univ) ∧
      ¬ Law (⊤ : SimpleGraph Bool) ({false}, ∅) := by
  constructor
  · simp [Law, bit]
  · intro h
    have hne : (⊤ : SimpleGraph Bool).Adj false true := by simp
    have := h false true hne (by simp [bit])
    simp [bit] at this

/-- Keeping the same vertex move but omitting the connection breaks the step. -/
theorem two_vertex_step :
    Step (⊤ : SimpleGraph Bool) 1 (start _) ({false}, univ) ∧
      ¬ Step (⊤ : SimpleGraph Bool) 1 (start _) ({false}, ∅) := by
  constructor
  · refine ⟨singleton_nonempty _, le_of_eq (card_singleton _), disjoint_empty_left _,
      ?_, ?_⟩
    · simp [start, Law, bit]
    · simpa [advance, start] using two_vertex_law.1
  · exact fun h => two_vertex_law.2 (by simpa [advance, start] using h.2.2.2.2)

/-- The two-vertex path admits two width-one moves, but needs its active name between them. -/
theorem two_vertex_run :
    Run (⊤ : SimpleGraph Bool) 1 (start _) [({false}, univ), ({true}, ∅)] ∧
      ¬ Run (⊤ : SimpleGraph Bool) 1 (start _) [({false}, ∅), ({true}, ∅)] := by
  constructor
  · have hall : ({false, true} : Finset Bool) = univ := by decide
    refine ⟨two_vertex_step.1, ⟨singleton_nonempty _, le_of_eq (card_singleton _),
      ?_, two_vertex_step.1.2.2.2.2, ?_⟩, ?_⟩
    · simp [advance, start]
    · simp [advance, start, Law, bit, hall]
    · simp [Run, advance, start, finish, hall]
  · exact fun h => two_vertex_step.2 h.1

/-- Splitting the two vertices gives a partition, while repeating one violates disjointness. -/
theorem two_vertex_partition :
    Partition 1 ∅ [{false}, {true}] ∧ ¬ Partition 1 ∅ [{false}, {false}, {true}] := by
  have hall : ({false, true} : Finset Bool) = univ := by decide
  simp [Partition, hall]

end Examples

section Primitive

/-- Membership is the normal form for the two indicators of Setting E.3. -/
@[simp] theorem bit_eq_true {α : Type u} [DecidableEq α] (S : Finset α) (x : α) :
    bit S x = true ↔ x ∈ S := decide_eq_true_iff

/-- Nonmembership is the normal form for zero in either indicator of Setting E.3. -/
@[simp] theorem bit_eq_false {α : Type u} [DecidableEq α] (S : Finset α) (x : α) :
    bit S x = false ↔ x ∉ S := decide_eq_false_iff_not

/-- Setting E.3, every bit assignment is represented uniquely by a finite set of names. -/
def bitEquiv (α : Type u) [Fintype α] [DecidableEq α] : Finset α ≃ (α → Bool) where
  toFun := bit
  invFun f := univ.filter fun x => f x = true
  left_inv S := by ext x; simp
  right_inv f := by funext x; simp [bit]

/-- The state representation preserves all primitive vertex and edge bits. -/
def stateEquiv [DecidableRel G.Adj] : State G ≃ ((V → Bool) × (G.edgeSet → Bool)) :=
  Equiv.prodCongr (bitEquiv V) (bitEquiv G.edgeSet)

/-- Step freshness is exactly the condition that only unmigrated vertices are selected. -/
theorem step_iff (w : ℕ) (x : State G) (e : Move G) :
    Step G w x e ↔ e.1.Nonempty ∧ width G e ≤ w ∧ e.1 ⊆ univ \ x.1 ∧
      Law G x ∧ Law G (advance G x e) := by
  have fresh : Disjoint x.1 e.1 ↔ e.1 ⊆ univ \ x.1 := by
    rw [disjoint_left]
    exact ⟨fun h _ he => mem_sdiff.mpr ⟨mem_univ _, fun hx => h hx he⟩,
      fun h _ hx he => (mem_sdiff.mp (h he)).2 hx⟩
  rw [Step, fresh]

/-- The empty suffix of a run tests the full terminal state, including inactive names. -/
theorem run_nil_iff (w : ℕ) (x : State G) : Run G w x [] ↔ x = finish G := Iff.rfl

/-- The first move and the remaining run share the state produced by the primitive update. -/
theorem run_cons_iff (w : ℕ) (x : State G) (e : Move G) (p : List (Move G)) :
    Run G w x (e :: p) ↔ Step G w x e ∧ Run G w (advance G x e) p := Iff.rfl

/-- The edgewise polynomial in Setting E.3 on the two elements of the field. -/
theorem bit_law_iff_polynomial (a s t : Bool) :
    (a = false → s = t) ↔
      (1 - (a.toNat : ZMod 2)) * ((s.toNat : ZMod 2) - (t.toNat : ZMod 2)) = 0 := by
  cases a <;> cases s <;> cases t <;> decide

omit [Fintype V] in
/-- Setting E.3, the whole system of primitive equations with the actual names of G. -/
theorem law_iff_polynomial (x : State G) :
    Law G x ↔ ∀ (u v : V) (h : G.Adj u v),
      (1 - ((bit x.2 ⟨s(u,v), h⟩).toNat : ZMod 2)) *
        (((bit x.1 u).toNat : ZMod 2) - ((bit x.1 v).toNat : ZMod 2)) = 0 := by
  simp only [Law, ← bit_law_iff_polynomial]

variable [DecidableRel G.Adj]

/-- The cut of Theorem E.4 counts an edge exactly when it has one endpoint in M. -/
def cut (M : Finset V) : Finset G.edgeSet :=
  univ.filter fun e : G.edgeSet => (e.1.toFinset ∩ M).card = 1

/-- The two-element count agrees with a change of phase across the edge. -/
theorem mem_cut_iff (M : Finset V) {u v : V} (h : G.Adj u v) :
    (⟨s(u,v), h⟩ : G.edgeSet) ∈ cut G M ↔ bit M u ≠ bit M v := by
  simp only [cut, mem_filter, mem_univ, true_and, Sym2.toFinset_mk_eq, ← filter_mem_eq_inter]
  by_cases hu : u ∈ M <;> by_cases hv : v ∈ M <;>
    simp [filter_insert, filter_singleton, bit, hu, hv, h.ne]

/-- Theorem E.4, edgewise lower bound and its converse. -/
theorem law_iff_cut_subset (x : State G) : Law G x ↔ cut G x.1 ⊆ x.2 := by
  constructor
  · intro hx e
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      intro hedge
      by_contra ha
      exact (mem_cut_iff G _ he).mp hedge (hx u v he ((bit_eq_false ..).mpr ha))
  · intro h u v huv hzero
    by_contra hne
    exact (bit_eq_false ..).mp hzero (h ((mem_cut_iff G _ huv).mpr hne))

/-- Proposition E.7(1). Every legal connection set contains this legal cut. -/
theorem isLeast_cut (M : Finset V) :
    IsLeast {A | Law G (M, A)} (cut G M) :=
  ⟨(law_iff_cut_subset G (M, cut G M)).mpr (Subset.refl _),
    fun A h => (law_iff_cut_subset G (M, A)).mp h⟩

/-- Uniqueness in Proposition E.7 is equality of actual names. -/
theorem isLeast_iff_eq_cut (M : Finset V) (A : Finset G.edgeSet) :
    IsLeast {C | Law G (M, C)} A ↔ A = cut G M :=
  ⟨fun h => h.unique (isLeast_cut G M), fun h => h ▸ isLeast_cut G M⟩

/-- The starting cut has no active names. -/
theorem cut_empty : cut G ∅ = ∅ := by
  ext e
  simp [cut]

/-- The final cut has no active names. -/
theorem cut_univ : cut G univ = ∅ := by
  have h : Law G (univ, ∅) := by simp [Law, bit]
  exact subset_empty.mp ((law_iff_cut_subset G (univ, ∅)).mp h)

end Primitive

section Prefixes

/-- Theorem E.4, migrated vertices after the first i blocks, constant after the last block. -/
def phaseAt (M : Finset V) (Bs : List (Finset V)) (i : ℕ) : Finset V :=
  (Bs.take i).foldl (· ∪ ·) M

/-- Reconstruct the complete intermediate state by applying the first i primitive updates. -/
def stateAt (x : State G) (p : List (Move G)) (i : ℕ) : State G :=
  (p.take i).foldl (advance G) x

omit [Fintype V] in
/-- Forgetting the names at any time gives the prefix union of the blocks. -/
theorem stateAt_fst (x : State G) (p : List (Move G)) (i : ℕ) :
    (stateAt G x p i).1 = phaseAt x.1 (p.map Prod.fst) i := by
  induction p generalizing x i with
  | nil => simp [stateAt, phaseAt]
  | cons e p ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (advance G x e) j

/-- Primitive endpoint checks suffice to verify all prefix states of a run. -/
theorem Run.law_stateAt {w : ℕ} {x : State G} {p : List (Move G)} (h : Run G w x p)
    (i : ℕ) : Law G (stateAt G x p i) := by
  induction p generalizing x i with
  | nil =>
    have hx : x = finish G := h
    simp [stateAt, hx, finish, Law, bit]
  | cons e p ih =>
    cases i with
    | zero => exact h.1.2.2.2.1
    | succ j => exact ih h.2 j

/-- Each move consumes a nonempty fresh block and the final phase covers V. -/
theorem Run.partition {w : ℕ} {x : State G} {p : List (Move G)} (h : Run G w x p) :
    Partition w x.1 (p.map Prod.fst) := by
  induction p generalizing x with
  | nil => exact congrArg Prod.fst (show x = finish G from h)
  | cons e p ih => exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, ih h.2⟩

/-- Theorem E.4 measures all states, including both endpoints. -/
def peak (p : List (Move G)) : ℕ :=
  (range (p.length + 1)).sup fun i => resource G (stateAt G (start G) p i)

variable [DecidableRel G.Adj]

/-- Theorem E.4, the maximum of the prefix cut sizes for an ordered list of blocks. -/
def cutPeak (Bs : List (Finset V)) : ℕ :=
  (range (Bs.length + 1)).sup fun i => (cut G (phaseAt ∅ Bs i)).card

/-- Theorem E.4 installs only the crossing edges after each block. -/
def install : Finset V → List (Finset V) → List (Move G)
  | _, [] => []
  | M, B :: Bs => (B, cut G (M ∪ B)) :: install (M ∪ B) Bs

/-- Installing the cuts leaves the ordered blocks unchanged. -/
theorem install_blocks (M : Finset V) (Bs : List (Finset V)) :
    (install G M Bs).map Prod.fst = Bs := by
  induction Bs generalizing M with
  | nil => rfl
  | cons B Bs ih => exact congrArg (B :: ·) (ih (M ∪ B))

/-- The prefix connection set of the canonical path equals the cut, also at time zero. -/
theorem stateAt_install (M : Finset V) (Bs : List (Finset V)) (i : ℕ) :
    stateAt G (M, cut G M) (install G M Bs) i =
      (phaseAt M Bs i, cut G (phaseAt M Bs i)) := by
  induction Bs generalizing M i with
  | nil => simp [stateAt, phaseAt, install]
  | cons B Bs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (M ∪ B) j

/-- Each canonical suffix satisfies both endpoint Laws and ends with all names inactive. -/
theorem Partition.run_install {w : ℕ} {M : Finset V} {Bs : List (Finset V)}
    (h : Partition w M Bs) : Run G w (M, cut G M) (install G M Bs) := by
  induction Bs generalizing M with
  | nil =>
    have hM : M = univ := h
    simp [Run, install, finish, hM, cut_univ]
  | cons B Bs ih =>
    exact ⟨⟨h.1, h.2.1, h.2.2.1, (isLeast_cut G M).1, (isLeast_cut G (M ∪ B)).1⟩,
      ih h.2.2.2⟩

/-- A canonical full run has the prescribed initial state. -/
theorem run_install {w : ℕ} {Bs : List (Finset V)} (h : Partition w ∅ Bs) :
    Run G w (start G) (install G ∅ Bs) := by
  simpa only [cut_empty, start] using Partition.run_install G h

/-- Pointwise minimum at each time, allowing an arbitrary surplus in the actual run. -/
theorem Run.cut_subset {w : ℕ} {p : List (Move G)} (h : Run G w (start G) p) (i : ℕ) :
    cut G (phaseAt ∅ (p.map Prod.fst) i) ⊆ (stateAt G (start G) p i).2 := by
  have hs := (law_iff_cut_subset G _).mp (Run.law_stateAt G h i)
  rw [stateAt_fst] at hs
  exact hs

/-- Proposition E.7(1). With the order fixed, the canonical run gives a least sequence
in the pointwise order. After the final step every sequence is constantly empty. -/
theorem isLeast_connections {w : ℕ} {Bs : List (Finset V)} (h : Partition w ∅ Bs) :
    IsLeast {C : ℕ → Finset G.edgeSet | ∃ p, Run G w (start G) p ∧
      p.map Prod.fst = Bs ∧ C = fun i => (stateAt G (start G) p i).2}
      (fun i => cut G (phaseAt ∅ Bs i)) := by
  constructor
  · refine ⟨install G ∅ Bs, run_install G h, install_blocks G _ _, ?_⟩
    funext i
    simpa only [cut_empty, start] using congrArg Prod.snd (stateAt_install G ∅ Bs i).symm
  · rintro _ ⟨p, hp, rfl, rfl⟩ i
    exact Run.cut_subset G hp i

/-- Theorem E.4, lower bound for each actual run, with the original blocks. -/
theorem Run.cutPeak_le_peak {w : ℕ} {p : List (Move G)} (h : Run G w (start G) p) :
    cutPeak G (p.map Prod.fst) ≤ peak G p := by
  rw [cutPeak, peak, List.length_map]
  exact sup_mono_fun fun i _ => card_le_card (Run.cut_subset G h i)

/-- Theorem E.4, exact upper bound for every prescribed order. -/
theorem peak_install (Bs : List (Finset V)) : peak G (install G ∅ Bs) = cutPeak G Bs := by
  have hl := congrArg List.length (install_blocks G ∅ Bs)
  rw [List.length_map] at hl
  rw [peak, cutPeak, hl]
  refine sup_congr rfl fun i _ => ?_
  have hs := stateAt_install G ∅ Bs i
  rw [cut_empty] at hs
  exact congrArg (resource G) hs

end Prefixes

end SHIGURE.NamedConnectionMigration
