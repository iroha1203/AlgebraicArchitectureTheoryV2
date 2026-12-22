import Formal.SHIGURE.Part7.ChangePathsCosts.TreeTerms

/-! # Reading all optimal assignments from the root down (Theorem E.6)

## Implementation notes

The min-plus table is the same one used by `Problem.solve`. Here the final join is
performed layer by layer. A new row is considered only for the input sent by the
chosen row at its parent. This avoids forming combinations of unrelated separator
values. A partial assignment has one entry at each visited bag and needs no filler
outside the visited set, even when some row types are empty. We prove equality
with the simultaneous join and with the original optimizer on timed variables.
-/

namespace SHIGURE.TreeOptimization

open Finset SimpleGraph

universe u v w z

namespace Problem

variable {T : Type u} {P : Layout T} {Y : T → Type v} {Z : T → Type w}

/-- Assign rows only to bags at depths strictly below the given bound. -/
abbrev Prefix (P : Layout T) (Y : T → Type v) (n : ℕ) :=
  ∀ t : {t : T // P.depth t < n}, Y t.val

/-- The prefix of a given complete choice of rows. -/
def initialRows (P : Layout T) (n : ℕ) (x : ∀ t, Y t) : Prefix P Y n :=
  fun t => x t.val

variable (A : Problem P Y Z) (ho : P.Ordered) (rows : ∀ t, Finset (Y t)) (σ : Z P.root)
    [DecidableEq T]

/-- The requested shared value at a node of a complete assignment. -/
def request (x : ∀ t, Y t) (t : T) : Z t :=
  if h : t = P.root then h.symm ▸ σ else A.send t h (x (P.parent t))

/-- Compute the same requested value using only the preceding layers. -/
def fromParent {n : ℕ} (p : Prefix P Y n) (t : {t : T // P.depth t < n + 1}) : Z t.val :=
  if h : t.val = P.root then h.symm ▸ σ
  else A.send t.val h (p ⟨P.parent t.val, lt_of_lt_of_le (ho _ h) (Nat.le_of_lt_succ t.property)⟩)

/-- The parent restriction on a prefix agrees with the full assignment restriction. -/
theorem fromParent_initialRows (n : ℕ) (x : ∀ t, Y t) (t : {t : T // P.depth t < n + 1}) :
    A.fromParent ho σ (initialRows P n x) t = A.request σ x t.val := by
  unfold fromParent request
  split <;> rfl

/-- All separator equations are equivalent to meeting the requested value at every node. -/
theorem linked_iff_request (x : ∀ t, Y t) :
    A.Linked σ x ↔ ∀ t, A.read t (x t) = A.request σ x t := by
  constructor
  · intro h t
    by_cases ht : t = P.root
    · subst t
      simpa [request] using h.1
    · rw [request, dif_neg ht]
      exact h.2 t ht
  · intro h
    refine ⟨by simpa [request] using h P.root, fun t ht => ?_⟩
    simpa [request, ht] using h t

variable [Fintype T] [∀ t, DecidableEq (Z t)]

/-- Pass the selected values to the next layer, branching on every matching row. -/
def extend {n : ℕ} (p : Prefix P Y n) : Finset (Prefix P Y (n + 1)) :=
  Fintype.piFinset fun t =>
    if h : P.depth t.val < n then {p ⟨t.val, h⟩}
    else (rows t.val).filter fun y => A.read t.val y = A.fromParent ho σ p t

/-- A full assignment extends exactly its preceding prefix, and only if every new
row is stored and has the shared input prescribed by that prefix. -/
theorem mem_extend_iff {n : ℕ} (p : Prefix P Y n) (x : ∀ t, Y t) :
    initialRows P (n + 1) x ∈ A.extend ho rows σ p ↔
      p = initialRows P n x ∧
      ∀ t, P.depth t = n → x t ∈ rows t ∧ A.read t (x t) = A.request σ x t := by
  rw [extend, Fintype.mem_piFinset]
  constructor
  · intro h
    have he : p = initialRows P n x := by
      funext t
      have hp := h ⟨t.val, Nat.lt_succ_of_lt t.property⟩
      rw [dif_pos t.property, mem_singleton] at hp
      exact hp.symm
    subst p
    refine ⟨rfl, ?_⟩
    intro t ht
    have hy := h ⟨t, by omega⟩
    rw [dif_neg (show ¬ P.depth t < n by omega), mem_filter, fromParent_initialRows] at hy
    exact hy
  · rintro ⟨rfl, h⟩ t
    by_cases ht : P.depth t.val < n
    · rw [dif_pos ht, mem_singleton]
      rfl
    · rw [dif_neg ht, mem_filter, fromParent_initialRows]
      exact h t.val (by have := t.property; omega)

variable [∀ t, DecidableEq (Y t)]

/-- Start with the unique empty tuple and extend each surviving prefix to the next depth. -/
def grow : (n : ℕ) → Finset (Prefix P Y n)
  | 0 => {fun t => False.elim (Nat.not_lt_zero _ t.property)}
  | n + 1 => (grow n).biUnion (A.extend ho rows σ)

/-- No matching prefix is discarded and no mismatched one is inserted. -/
theorem mem_grow_iff (n : ℕ) (x : ∀ t, Y t) :
    initialRows P n x ∈ A.grow ho rows σ n ↔
      ∀ t, P.depth t < n → x t ∈ rows t ∧ A.read t (x t) = A.request σ x t := by
  induction n with
  | zero =>
    rw [grow, mem_singleton]
    exact ⟨fun _ t h => False.elim (Nat.not_lt_zero _ h),
      fun _ => funext fun t => False.elim (Nat.not_lt_zero _ t.property)⟩
  | succ n ih =>
    rw [grow, mem_biUnion]
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨rfl, h⟩ := (A.mem_extend_iff ho rows σ p x).mp he
      intro t ht
      by_cases hlt : P.depth t < n
      · exact ih.mp hp t hlt
      · exact h t (by omega)
    · intro h
      refine ⟨_, ih.mpr (fun t ht => h t (Nat.lt_succ_of_lt ht)), ?_⟩
      exact (A.mem_extend_iff ho rows σ _ x).mpr ⟨rfl, fun t ht => h t (by omega)⟩

/-- At the last depth all nodes have been reached. -/
def finish (P : Layout T) (p : Prefix P Y (univ.sup P.depth + 1)) : ∀ t, Y t :=
  fun t => p ⟨t, Nat.lt_succ_of_le (le_sup (mem_univ t))⟩

/-- Read the final combinations of all selected rows. -/
def joinFromRoot : Finset (∀ t, Y t) :=
  (A.grow ho rows σ (univ.sup P.depth + 1)).image (finish P)

/-- The top-down join is exactly simultaneous agreement on the shared values. -/
theorem joinFromRoot_eq :
    A.joinFromRoot ho rows σ = (Fintype.piFinset rows).filter (A.Linked σ) := by
  ext x
  rw [joinFromRoot, mem_image, mem_filter, Fintype.mem_piFinset, linked_iff_request]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h := (A.mem_grow_iff ho rows σ (univ.sup P.depth + 1) (finish P p)).mp hp
    have he (t : T) := h t (Nat.lt_succ_of_le (le_sup (mem_univ t)))
    exact ⟨fun t => (he t).1, fun t => (he t).2⟩
  · rintro ⟨hs, he⟩
    exact ⟨_, (A.mem_grow_iff ho rows σ _ x).mpr (fun t _ => ⟨hs t, he t⟩), rfl⟩

variable [∀ t, Fintype (Y t)] [∀ t, Fintype (Z t)]

/-- Theorem E.6, materialized bottom-up values followed by top-down recovery. -/
def backtrack : Value × Finset (∀ t, Y t) :=
  let D := lookup (A.compute (univ.sup P.depth + 1))
  let keep := fun t => univ.filter fun y : Y t =>
    D t (A.read t y) ≠ ⊤ ∧ A.score D t y = D t (A.read t y)
  (D P.root σ, A.joinFromRoot ho keep σ)

/-- The two joining algorithms retain exactly the same ties at every requested input. -/
theorem backtrack_eq : A.backtrack ho σ = A.solve σ := by
  rw [A.solve_eq ho]
  unfold backtrack
  rw [A.lookup_final ho]
  exact congrArg (Prod.mk _) (A.joinFromRoot_eq ho A.stored σ)

end Problem

section Global

variable {T : Type u} [DecidableEq T] [Fintype T]
    {I : Type v} [DecidableEq I] [Fintype I] {X : I → Type w}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Q : Type z} [Fintype Q] (F : Q → Term X)
    {G : SimpleGraph T} [DecidableRel G.Adj] (hG : G.IsTree) (r : T)
    (B : T → Finset I) (hr : ∀ i, (G.induce {t | i ∈ B t}).Connected)
    (site : Q → T) (hs : ∀ q, (F q).support ⊆ B (site q))

/-- Use the same proven gluing operation after the root-to-leaf traversal. -/
def optimizeFromRoot : Value × Finset (∀ i, X i) :=
  let A := bagProblem (orient hG r) B (bagFee F B site hs)
  let σ := emptyInput X (orient hG r) B
  let out := A.backtrack (orient_ordered hG r) σ
  let link (y : {y // y ∈ out.2}) : A.Linked σ y.val :=
    ((A.solve_spec (orient_ordered hG r) σ).2.1 y.val).mp
      (by rw [← A.backtrack_eq (orient_ordered hG r) σ]; exact y.property) |>.1
  (out.1, out.2.attach.image fun y => glue hG r hr (link y))

/-- On the original variables, downward propagation yields precisely all
assignments of the optimizer at the same computed cost. -/
theorem optimizeFromRoot_eq :
    optimizeFromRoot F hG r B hr site hs = optimize F hG r B hr site hs := by
  let A := bagProblem (orient hG r) B (bagFee F B site hs)
  let σ := emptyInput X (orient hG r) B
  have he := A.backtrack_eq (orient_ordered hG r) σ
  apply Prod.ext
  · change (A.backtrack (orient_ordered hG r) σ).1 = (A.solve σ).1
    rw [he]
  · ext x
    rw [mem_optimize_iff_rows]
    unfold optimizeFromRoot
    constructor
    · intro h
      obtain ⟨y, _, rfl⟩ := mem_image.mp h
      rw [family_glue]
      have hy : y.val ∈ (A.solve σ).2 := by rw [← he]; exact y.property
      exact hy
    · intro h
      have hy : family B x ∈ (A.backtrack (orient_ordered hG r) σ).2 := by rw [he]; exact h
      refine mem_image.mpr ⟨⟨family B x, hy⟩, mem_attach _ _, ?_⟩
      exact glue_family hG r hr (bagFee F B site hs) x

end Global

end SHIGURE.TreeOptimization
