import Formal.SHIGURE.Part7.ChangePathsCosts.NamedConnectionMigration

/-! # Finite search over ordered partitions for Theorem E.4

## Implementation notes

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
variable {V : Type u} (G : SimpleGraph V) [DecidableEq V] [Fintype V]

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
