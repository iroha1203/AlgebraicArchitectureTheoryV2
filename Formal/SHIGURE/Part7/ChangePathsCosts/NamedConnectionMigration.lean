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

An ordered partition is read from left to right with the already migrated set as accumulator.
The same accumulator lets the enumerator discard overlaps before descending into a suffix.
`partition_iff` compares this test with pairwise disjointness and full coverage.
The finite input provides a vertex enumeration, equality and adjacency tests. The search
uses these tables, including for enumerating the actual edges of `G`. Returning a nonempty
finite set of canonical minimizers avoids imposing a tie-breaking order on vertex names.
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
  ⟨(law_iff_cut_subset G _).mpr (Subset.refl _), fun _ h => (law_iff_cut_subset G _).mp h⟩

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
  exact subset_empty.mp ((law_iff_cut_subset G _).mp h)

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

section Enumeration

/-- The recursive partition test checks the usual ordered disjoint cover conditions.
The last fold is the union of the already migrated set and all blocks. -/
theorem partition_iff (w : ℕ) (M : Finset V) (Bs : List (Finset V)) :
    Partition w M Bs ↔
      (∀ B ∈ Bs, B.Nonempty ∧ B.card ≤ w) ∧
      Bs.Pairwise Disjoint ∧ (∀ B ∈ Bs, Disjoint M B) ∧ Bs.foldl (· ∪ ·) M = univ := by
  induction Bs generalizing M with
  | nil => simp [Partition]
  | cons B Bs ih =>
    simp only [Partition, ih, List.forall_mem_cons, List.pairwise_cons,
      List.foldl_cons, disjoint_union_left]
    constructor
    · rintro ⟨hne, hw, hd, ht, hp, hf, hu⟩
      exact ⟨⟨⟨hne, hw⟩, ht⟩, ⟨fun C hc => (hf C hc).2, hp⟩,
        ⟨hd, fun C hc => (hf C hc).1⟩, hu⟩
    · rintro ⟨⟨⟨hne, hw⟩, ht⟩, ⟨hb, hp⟩, ⟨hd, hm⟩, hu⟩
      exact ⟨hne, hw, hd, ht, hp, fun C hc => ⟨hm C hc, hb C hc⟩, hu⟩

/-- Every step strictly increases the number of migrated vertices. -/
theorem Partition.length_le {w : ℕ} {M : Finset V} {Bs : List (Finset V)}
    (h : Partition w M Bs) : M.card + Bs.length ≤ Fintype.card V := by
  induction Bs generalizing M with
  | nil => exact card_le_univ M
  | cons B Bs ih =>
    have ht := ih h.2.2.2
    rw [card_union_of_disjoint h.2.2.1] at ht
    have hb := card_pos.mpr h.1
    rw [List.length_cons]
    omega

omit [Fintype V] in
/-- Prefix unions for singleton blocks are the ordinary initial segments of a vertex order. -/
theorem foldl_singletons (M : Finset V) (l : List V) :
    (l.map fun v => ({v} : Finset V)).foldl (· ∪ ·) M = M ∪ l.toFinset := by
  induction l generalizing M with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.foldl_cons, ih, union_assoc, List.toFinset_cons, singleton_union]

/-- A vertex order gives an admissible partition at each positive width. -/
theorem singleton_partition_iff {w : ℕ} (hw : 0 < w) (l : List V) :
    Partition w ∅ (l.map fun v => ({v} : Finset V)) ↔ l.Nodup ∧ l.toFinset = univ := by
  rw [partition_iff, foldl_singletons, empty_union]
  have hp : (l.map fun v => ({v} : Finset V)).Pairwise Disjoint ↔ l.Nodup := by
    rw [List.pairwise_map]
    simp only [disjoint_singleton, List.Nodup]
  simp [hp, show 1 ≤ w from hw]

/-- At width one, there is no other kind of partition. -/
theorem partition_one_iff (Bs : List (Finset V)) :
    Partition 1 ∅ Bs ↔ ∃ l : List V, l.Nodup ∧ l.toFinset = univ ∧
      Bs = l.map (fun v => ({v} : Finset V)) := by
  constructor
  · intro h
    have hsize := ((partition_iff 1 ∅ Bs).mp h).1
    have ht : ∃ l : List V, Bs = l.map (fun v => ({v} : Finset V)) := by
      clear h
      induction Bs with
      | nil => exact ⟨[], rfl⟩
      | cons B Bs ih =>
        obtain ⟨hne, hle⟩ := hsize B List.mem_cons_self
        obtain ⟨v, rfl⟩ := card_eq_one.mp (Nat.le_antisymm hle (card_pos.mpr hne))
        obtain ⟨l, rfl⟩ := ih fun C hC => hsize C (List.mem_cons_of_mem _ hC)
        exact ⟨v :: l, rfl⟩
    obtain ⟨l, rfl⟩ := ht
    obtain ⟨hn, hu⟩ := (singleton_partition_iff (by decide : 0 < 1) l).mp h
    exact ⟨l, hn, hu, rfl⟩
  · rintro ⟨l, hn, hu, rfl⟩
    exact (singleton_partition_iff (by decide : 0 < 1) l).mpr ⟨hn, hu⟩

/-- Finite search in Theorem E.4. At each recursion level the remaining step count decreases
and every fresh nonempty block of permitted size is tried. -/
def enumerate (w : ℕ) : ℕ → Finset V → Finset (List (Finset V))
  | 0, M => ({[]} : Finset (List (Finset V))).filter fun _ => M = univ
  | n + 1, M =>
    ({[]} : Finset (List (Finset V))).filter (fun _ => M = univ) ∪
      (((univ : Finset V).powerset.filter fun B =>
        B.Nonempty ∧ B.card ≤ w ∧ Disjoint M B).biUnion fun B =>
          (enumerate w n (M ∪ B)).image (B :: ·))

/-- Soundness and completeness of bounded enumeration, including zero remaining steps. -/
theorem mem_enumerate_iff (w n : ℕ) (M : Finset V) (Bs : List (Finset V)) :
    Bs ∈ enumerate w n M ↔ Partition w M Bs ∧ Bs.length ≤ n := by
  induction n generalizing M Bs with
  | zero => cases Bs <;> by_cases hm : M = univ <;> simp [enumerate, Partition, hm]
  | succ n ih =>
    cases Bs with
    | nil => by_cases hm : M = univ <;> simp [enumerate, Partition, hm]
    | cons B Bs =>
      simp only [enumerate, mem_union, mem_filter, mem_singleton, List.cons_ne_nil,
        false_and, false_or, mem_biUnion, mem_powerset, subset_univ, true_and, mem_image,
        List.cons.injEq, ih, Partition, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨C, ⟨hne, hw, hd⟩, Cs, ⟨h, hl⟩, rfl, rfl⟩
        exact ⟨⟨hne, hw, hd, h⟩, hl⟩
      · rintro ⟨⟨hne, hw, hd, h⟩, hl⟩
        exact ⟨B, ⟨hne, hw, hd⟩, Bs, ⟨h, hl⟩, rfl, rfl⟩

/-- The vertex count is a sufficient bound for the full search. -/
theorem mem_full_enumeration_iff (w : ℕ) (Bs : List (Finset V)) :
    Bs ∈ enumerate w (Fintype.card V) ∅ ↔ Partition w ∅ Bs := by
  rw [mem_enumerate_iff]
  exact and_iff_left_of_imp fun h => by simpa using h.length_le

/-- At positive width a singleton order exists, including the empty list on the empty graph.
The list representative of the finite set is used only in this existence proof. -/
theorem enumeration_nonempty (V : Type u) [DecidableEq V] [Fintype V]
    {w : ℕ} (hw : 0 < w) : (enumerate w (Fintype.card V) (∅ : Finset V)).Nonempty := by
  let l := (univ : Finset V).toList
  refine ⟨l.map (fun v => ({v} : Finset V)), (mem_full_enumeration_iff _ _).mpr ?_⟩
  exact (singleton_partition_iff hw l).mpr ⟨nodup_toList _, toList_toFinset _⟩

end Enumeration

section Optimum

variable [DecidableRel G.Adj]

/-- Theorem E.4, executable minimum b_w(G) over all the enumerated cut peaks. -/
def minPeak (w : ℕ) (hw : 0 < w) : ℕ :=
  ((enumerate w (Fintype.card V) ∅).image (cutPeak G)).min'
    ((enumeration_nonempty V hw).image _)

/-- Theorem E.4, the computed value is precisely the minimum over ordered partitions. -/
theorem isLeast_cutPeak (w : ℕ) (hw : 0 < w) :
    IsLeast {m | ∃ Bs, Partition w ∅ Bs ∧ cutPeak G Bs = m} (minPeak G w hw) := by
  constructor
  · obtain ⟨Bs, hB, he⟩ := mem_image.mp
      (min'_mem _ ((enumeration_nonempty V hw).image (cutPeak G)))
    exact ⟨Bs, (mem_full_enumeration_iff _ _).mp hB, he⟩
  · rintro _ ⟨Bs, hB, rfl⟩
    exact min'_le _ _ (mem_image_of_mem (cutPeak G)
      ((mem_full_enumeration_iff _ _).mpr hB))

/-- Theorem E.4, no legal sequence of connection updates can do better. -/
theorem Run.minPeak_le {w : ℕ} (hw : 0 < w) {p : List (Move G)}
    (hp : Run G w (start G) p) : minPeak G w hw ≤ peak G p :=
  ((isLeast_cutPeak G w hw).2 ⟨_, Run.partition G hp, rfl⟩).trans (Run.cutPeak_le_peak G hp)

/-- All canonical minimizers, without choosing any ordering on vertex names. -/
def optimalRuns (w : ℕ) (hw : 0 < w) : Finset (List (Move G)) :=
  ((enumerate w (Fintype.card V) ∅).filter fun Bs => cutPeak G Bs = minPeak G w hw).image
    (install G ∅)

/-- Soundness and completeness for the canonical runs returned by the finite search. -/
theorem mem_optimalRuns_iff {w : ℕ} (hw : 0 < w) (p : List (Move G)) :
    p ∈ optimalRuns G w hw ↔ Run G w (start G) p ∧ peak G p = minPeak G w hw ∧
      p = install G ∅ (p.map Prod.fst) := by
  constructor
  · intro hp
    obtain ⟨Bs, hB, rfl⟩ := mem_image.mp hp
    obtain ⟨hB, he⟩ := mem_filter.mp hB
    exact ⟨run_install G ((mem_full_enumeration_iff _ _).mp hB),
      (peak_install G Bs).trans he, by rw [install_blocks]⟩
  · rintro ⟨hp, he, hi⟩
    refine mem_image.mpr ⟨_, mem_filter.mpr
      ⟨(mem_full_enumeration_iff _ _).mpr (Run.partition G hp), ?_⟩, hi.symm⟩
    rw [← peak_install, ← hi, he]

/-- Theorem E.4 always returns an attaining path for a positive width. -/
theorem optimalRuns_nonempty (w : ℕ) (hw : 0 < w) : (optimalRuns G w hw).Nonempty := by
  obtain ⟨Bs, hB, he⟩ := (isLeast_cutPeak G w hw).1
  exact ⟨install G ∅ Bs, mem_image.mpr ⟨Bs, mem_filter.mpr
    ⟨(mem_full_enumeration_iff _ _).mpr hB, he⟩, rfl⟩⟩

/-- Theorem E.4, minimum over all actual runs with the given width bound, including attainment. -/
theorem isLeast_peak (w : ℕ) (hw : 0 < w) :
    IsLeast {m | ∃ p, Run G w (start G) p ∧ peak G p = m} (minPeak G w hw) := by
  constructor
  · obtain ⟨p, hp⟩ := optimalRuns_nonempty G w hw
    obtain ⟨hr, he, _⟩ := (mem_optimalRuns_iff G hw p).mp hp
    exact ⟨p, hr, he⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact Run.minPeak_le G hw hp

/-- The only order on an empty graph has zero peak. -/
theorem minPeak_empty [IsEmpty V] (w : ℕ) (hw : 0 < w) : minPeak G w hw = 0 := by
  have h : Partition w (∅ : Finset V) [] :=
    eq_univ_iff_forall.mpr fun i => isEmptyElim i
  apply Nat.eq_zero_of_le_zero
  refine (isLeast_cutPeak G w hw).2 ⟨[], h, ?_⟩
  simp [cutPeak, phaseAt, cut_empty]

/-- Largest cut across all initial segments in a vertex order. -/
def orderPeak (l : List V) : ℕ :=
  (range (l.length + 1)).sup fun i => (cut G (l.take i).toFinset).card

/-- The singleton-block and vertex-order maxima read exactly the same cuts. -/
theorem cutPeak_singletons (l : List V) :
    cutPeak G (l.map fun v => ({v} : Finset V)) = orderPeak G l := by
  simp only [cutPeak, orderPeak, List.length_map, phaseAt, ← List.map_take,
    foldl_singletons, empty_union]

/-- Theorem E.4 at width one computes cutwidth over every permutation of the vertex set. -/
theorem minPeak_one_is_cutwidth :
    IsLeast {m | ∃ l : List V, l.Nodup ∧ l.toFinset = univ ∧ orderPeak G l = m}
      (minPeak G 1 (by decide)) := by
  have h := isLeast_cutPeak G 1 (by decide)
  constructor
  · obtain ⟨Bs, hB, he⟩ := h.1
    obtain ⟨l, hn, hu, rfl⟩ := (partition_one_iff _).mp hB
    exact ⟨l, hn, hu, (cutPeak_singletons G l).symm.trans he⟩
  · rintro _ ⟨l, hn, hu, rfl⟩
    exact h.2 ⟨_, (partition_one_iff _).mpr ⟨l, hn, hu, rfl⟩, cutPeak_singletons G l⟩

end Optimum

section Connected

omit [Fintype V] in
/-- With no active names the primitive equality propagates along every graph walk. -/
theorem bit_eq_of_reachable {M : Finset V} (h : Law G (M, ∅)) {u v : V}
    (huv : G.Reachable u v) : bit M u = bit M v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => rfl
  | cons hxy _ ih => exact (h _ _ hxy (by simp)).trans ih

/-- First consequence of Theorem E.4. For a connected graph the only states with
no active names have all phases zero or all phases one. -/
theorem law_empty_iff (hc : G.Connected) (M : Finset V) :
    Law G (M, ∅) ↔ M = ∅ ∨ M = univ := by
  constructor
  · intro h
    rcases M.eq_empty_or_nonempty with he | ⟨v, hv⟩
    · exact Or.inl he
    · right
      refine eq_univ_iff_forall.mpr fun u => (bit_eq_true M u).mp ?_
      exact (bit_eq_of_reachable G h (hc u v)).trans ((bit_eq_true M v).mpr hv)
  · rintro (rfl | rfl) <;> simp [Law, bit]

omit [Fintype V] in
/-- The intermediate states use exactly the connection sets recorded by the moves. -/
theorem stateAt_empty_iff (x : State G) (p : List (Move G)) :
    (∀ i ≤ p.length, (stateAt G x p i).2 = ∅) ↔ x.2 = ∅ ∧ ∀ e ∈ p, e.2 = ∅ := by
  induction p generalizing x with
  | nil => simp [stateAt]
  | cons e p ih =>
    rw [List.length_cons, List.forall_mem_cons]
    have ht := ih (advance G x e)
    change (∀ i ≤ p.length, (stateAt G (advance G x e) p i).2 = ∅) ↔
      e.2 = ∅ ∧ ∀ a ∈ p, a.2 = ∅ at ht
    rw [← ht]
    constructor
    · intro h
      exact ⟨h 0 (Nat.zero_le _), fun i hi => h (i + 1) (Nat.succ_le_succ hi)⟩
    · rintro ⟨hx, hp⟩ (_ | i) hi
      · exact hx
      · exact hp i (Nat.le_of_succ_le_succ hi)

omit [Fintype V] in
/-- A zero resource budget excludes every connection, even for a single intermediate state. -/
theorem peak_zero_iff (p : List (Move G)) :
    peak G p = 0 ↔ ∀ e ∈ p, e.2 = ∅ := by
  rw [← Nat.le_zero, peak, Finset.sup_le_iff]
  simp only [mem_range, Nat.lt_succ_iff, resource, Nat.le_zero, card_eq_zero,
    stateAt_empty_iff, start, true_and]

/-- Nonempty graphs require an actual first move. -/
theorem not_run_nil [Nonempty V] (w : ℕ) : ¬ Run G w (start G) [] := by
  intro h
  have he : (∅ : Finset V) = univ := congrArg Prod.fst (show start G = finish G from h)
  obtain ⟨v⟩ := ‹Nonempty V›
  exact notMem_empty v (he.symm ▸ mem_univ v)

/-- The width of a run on a nonempty graph is positive, independently of its connections. -/
theorem Run.width_pos [Nonempty V] {w : ℕ} {p : List (Move G)}
    (h : Run G w (start G) p) : 0 < w := by
  cases p with
  | nil => exact (not_run_nil G w h).elim
  | cons e p => exact (card_pos.mpr h.1.1).trans_le h.1.2.1

/-- In a connected graph a first move without connections has to change all vertices. -/
theorem Run.card_le_width_of_peak_zero (hc : G.Connected) {w : ℕ} {p : List (Move G)}
    (h : Run G w (start G) p) (hzero : peak G p = 0) : Fintype.card V ≤ w := by
  cases p with
  | nil =>
    letI := hc.nonempty
    exact (not_run_nil G w h).elim
  | cons e p =>
    have he := (peak_zero_iff G _).mp hzero e List.mem_cons_self
    have hl : Law G (e.1, ∅) := by simpa [advance, start, he] using h.1.2.2.2.2
    have hu := ((law_empty_iff G hc _).mp hl).resolve_left h.1.1.ne_empty
    simpa only [width, hu, card_univ] using h.1.2.1

/-- First consequence of Theorem E.4. A connected graph larger than w cannot migrate
at width w if every connection is forbidden. -/
theorem no_connection_impossible (hc : G.Connected) {w : ℕ} (hw : w < Fintype.card V) :
    ¬ ∃ p, Run G w (start G) p ∧ peak G p = 0 := by
  rintro ⟨p, hp, he⟩
  exact hw.not_ge (Run.card_le_width_of_peak_zero G hc hp he)

end Connected

section Width

/-- Relaxing the width bound does not require changing any intermediate state. -/
theorem Run.mono {w w' : ℕ} {x : State G} {p : List (Move G)}
    (h : Run G w x p) (hww' : w ≤ w') : Run G w' x p := by
  induction p generalizing x with
  | nil => exact h
  | cons e p ih =>
    exact ⟨⟨h.1.1, h.1.2.1.trans hww', h.1.2.2⟩, ih h.2⟩

/-- The single all-vertex block costs no connections, so every budget is feasible
at the largest width in the search. -/
theorem simultaneous_run [Nonempty V] :
    Run G (Fintype.card V) (start G) [(univ, ∅)] ∧
      peak G [(univ, ∅)] = 0 := by
  constructor
  · simp [Run, Step, width, advance, start, finish, Law, bit]
  · exact (peak_zero_iff G _).mpr (by simp)

variable [DecidableRel G.Adj]

/-- Resource feasibility at any positive width is decided by the enumerated minimum. -/
theorem minPeak_le_iff {w : ℕ} (hw : 0 < w) (b : ℕ) :
    minPeak G w hw ≤ b ↔ ∃ p, Run G w (start G) p ∧ peak G p ≤ b := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := (isLeast_peak G w hw).1
    exact ⟨p, hp, he.trans_le h⟩
  · rintro ⟨p, hp, hle⟩
    exact (Run.minPeak_le G hw hp).trans hle

/-- The second consequence of Theorem E.4 tests each of the widths 1 through |V| once. -/
def feasibleWidths (b : ℕ) : Finset ℕ :=
  ((range (Fintype.card V)).filter fun k => minPeak G (k + 1) (Nat.succ_pos _) ≤ b).image
    Nat.succ

/-- Exact finite search domain and numerical test for a candidate width. -/
theorem mem_feasibleWidths_iff (b w : ℕ) :
    w ∈ feasibleWidths G b ↔ ∃ hw : 0 < w, w ≤ Fintype.card V ∧ minPeak G w hw ≤ b := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := mem_image.mp h
    exact ⟨Nat.succ_pos _, mem_range.mp (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩
  · rintro ⟨hw, hn, he⟩
    cases w with
    | zero => exact (Nat.lt_irrefl _ hw).elim
    | succ k => exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_range.mpr hn, he⟩, rfl⟩

variable [Nonempty V]

/-- The all-vertex update ensures that minimization never takes an empty minimum. -/
theorem feasibleWidths_nonempty (b : ℕ) : (feasibleWidths G b).Nonempty := by
  refine ⟨Fintype.card V, (mem_feasibleWidths_iff G b _).mpr
    ⟨Fintype.card_pos, le_rfl, (minPeak_le_iff G Fintype.card_pos b).mpr ?_⟩⟩
  exact ⟨_, (simultaneous_run G).1, (simultaneous_run G).2.trans_le (Nat.zero_le _)⟩

/-- Computable necessary width for the prescribed budget on a nonempty graph. -/
def requiredWidth (b : ℕ) : ℕ :=
  (feasibleWidths G b).min' (feasibleWidths_nonempty G b)

/-- The numerical formula of the second consequence of Theorem E.4, with attainment. -/
theorem isLeast_feasibleWidth (b : ℕ) :
    IsLeast {w | ∃ hw : 0 < w, w ≤ Fintype.card V ∧ minPeak G w hw ≤ b}
      (requiredWidth G b) := by
  exact ⟨(mem_feasibleWidths_iff G b _).mp (min'_mem _ (feasibleWidths_nonempty G b)),
    fun _ h => min'_le _ _ ((mem_feasibleWidths_iff G b _).mpr h)⟩

/-- The computed answer is also minimal over all actual runs and all width bounds,
including zero and widths exceeding the finite search range. -/
theorem isLeast_runWidth (b : ℕ) :
    IsLeast {w | ∃ p, Run G w (start G) p ∧ peak G p ≤ b} (requiredWidth G b) := by
  obtain ⟨hw, hn, he⟩ := (isLeast_feasibleWidth G b).1
  constructor
  · exact (minPeak_le_iff G hw b).mp he
  · rintro w ⟨p, hp, hle⟩
    rcases le_total w (Fintype.card V) with hw' | hw'
    · exact (isLeast_feasibleWidth G b).2
        ⟨Run.width_pos G hp, hw', (Run.minPeak_le G _ hp).trans hle⟩
    · exact hn.trans hw'

/-- The output is a sharp threshold for feasibility under the two simultaneous constraints. -/
theorem requiredWidth_le_iff (b w : ℕ) :
    requiredWidth G b ≤ w ↔ ∃ p, Run G w (start G) p ∧ peak G p ≤ b := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := (isLeast_runWidth G b).1
    exact ⟨p, Run.mono G hp h, he⟩
  · exact fun h => (isLeast_runWidth G b).2 h

end Width

end SHIGURE.NamedConnectionMigration
