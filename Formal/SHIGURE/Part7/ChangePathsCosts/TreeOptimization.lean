import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.NNRat.Order

/-! # Finite min-plus tables for a rooted tree (Theorem E.6)

## Implementation notes

A row of type `Y t` is a complete assignment on bag t. Values of type `Z t` are
assignments on the intersection with its parent. These types may depend on the bag
and may be empty. The root has an external input, instantiated by the unique empty
assignment. No assignment or minimum is supplied by the input.

The computations below need only the parent and depth tables of a rooted tree.
The correctness proofs use strict increase of depth along child edges. A sweep
adds one more available layer of descendants, so a finite upper bound on depth
gives structural termination. The stored rows include every tie at a finite minimum.
Their dependent product followed by an edge agreement check combines precisely
the stored choices. Values in `WithTop ℚ≥0` distinguish impossibility from cost zero.
-/

namespace SHIGURE.TreeOptimization

open Finset

universe u v w

/-- Theorem E.6 uses exact nonnegative rational costs with the empty minimum at infinity. -/
abbrev Value := WithTop ℚ≥0

/-- Parent and depth tables after choosing a root. The parent entry at the root is ignored. -/
@[ext] structure Layout (T : Type u) where
  /-- Bag receiving the external input. -/
  root : T
  /-- Immediate predecessor of each non-root bag. -/
  parent : T → T
  /-- Distance from the root in the tree application. -/
  depth : T → ℕ

variable {T : Type u} {Y : T → Type v} {Z : T → Type w}

/-- The orientation property used by the two directions of the dynamic program. -/
def Layout.Ordered (P : Layout T) : Prop :=
  ∀ u, u ≠ P.root → P.depth (P.parent u) < P.depth u

/-- The primitive bag evaluations and restrictions of Theorem E.6. -/
structure Problem (P : Layout T) (Y : T → Type v) (Z : T → Type w) where
  /-- Restriction of a row to its separator. -/
  read (t : T) : Y t → Z t
  /-- Restriction of the parent row to the same separator. -/
  send (u : T) : u ≠ P.root → Y (P.parent u) → Z u
  /-- Local sum of costs, with infinity for a failed relation. -/
  fee (t : T) : Y t → Value

namespace Problem

variable {P : Layout T} (A : Problem P Y Z)

/-- Edge agreements plus the requested external input at the root. -/
def Linked (σ : Z P.root) (x : ∀ t, Y t) : Prop :=
  A.read P.root (x P.root) = σ ∧
    ∀ u (h : u ≠ P.root), A.read u (x u) = A.send u h (x (P.parent u))

variable [DecidableEq T] [Fintype T]

/-- A whole assignment pays each local fee exactly once. -/
def total (x : ∀ t, Y t) : Value := ∑ t, A.fee t (x t)

omit [DecidableEq T] in
/-- Evaluate the whole assignment as a sum over the bags, without a comparison on nodes. -/
theorem total_eq_sum (x : ∀ t, Y t) : A.total x = ∑ t, A.fee t (x t) := rfl

/-- Contribution of one potential child to the sum in Theorem E.6. The parent test
lets us sum over the fixed finite node type without choosing an order on children. -/
def child (D : ∀ t, Z t → Value) (t : T) (y : Y t) (u : T) : Value :=
  if h : u ≠ P.root ∧ P.parent u = t then
    D u (A.send u h.1 (h.2.symm ▸ y))
  else 0

omit [Fintype T] in
/-- An immediate child is queried with the restriction of the parent row. -/
theorem child_of_parent (D : ∀ t, Z t → Value) {t : T} (y : Y t) {u : T}
    (h : u ≠ P.root ∧ P.parent u = t) :
    A.child D t y u = D u (A.send u h.1 (h.2.symm ▸ y)) := dif_pos h

omit [Fintype T] in
/-- Nodes off the child list contribute zero, including the root itself. -/
theorem child_eq_zero (D : ∀ t, Z t → Value) {t : T} (y : Y t) {u : T}
    (h : ¬(u ≠ P.root ∧ P.parent u = t)) : A.child D t y u = 0 := dif_neg h

/-- Add the independent child values for the chosen parent row. -/
def score (D : ∀ t, Z t → Value) (t : T) (y : Y t) : Value :=
  A.fee t y + ∑ u, A.child D t y u

/-- Separate the fee for this row from the sum of incoming child messages. -/
theorem score_eq_fee_add (D : ∀ t, Z t → Value) (t : T) (y : Y t) :
    A.score D t y = A.fee t y + ∑ u, A.child D t y u := rfl

variable [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Z t)]

/-- One application of the leaf-to-root minimum, including empty candidate sets. -/
def update (D : ∀ t, Z t → Value) (t : T) (σ : Z t) : Value :=
  (univ.filter fun y : Y t => A.read t y = σ).inf (A.score D t)

/-- Truncating before the next bag makes that continuation infeasible. -/
def sweep : ℕ → ∀ t, Z t → Value
  | 0 => fun _ _ => ⊤
  | n + 1 => A.update (sweep n)

/-- One further sweep takes the minimum over all compatible rows at the previous stage. -/
theorem sweep_succ_apply (n : ℕ) (t : T) (σ : Z t) :
    A.sweep (n + 1) t σ =
      (univ.filter fun y : Y t => A.read t y = σ).inf (A.score (A.sweep n) t) := rfl

/-- Theorem E.6, the table at every bag and every separator assignment. -/
def entry (t : T) : Z t → Value :=
  A.sweep (univ.sup P.depth + 1 - P.depth t) t

/-- Store all minimizing rows of finite value, keyed by their own separator input. -/
def stored (t : T) : Finset (Y t) :=
  univ.filter fun y =>
    A.entry t (A.read t y) ≠ ⊤ ∧ A.score A.entry t y = A.entry t (A.read t y)

/-- Finite separator comparisons decide the agreement test. -/
instance decidableLinked (σ : Z P.root) (x : ∀ t, Y t) : Decidable (A.Linked σ x) := by
  unfold Linked
  infer_instance

/-- All combinations of stored choices which transmit the right separator values. -/
def assemble (σ : Z P.root) : Finset (∀ t, Y t) :=
  (Fintype.piFinset A.stored).filter (A.Linked σ)

end Problem

section Examples

/-- Two bags sharing one bit. -/
def pairLayout : Layout Bool := ⟨false, fun _ => false, Bool.toNat⟩

/-- The root reads its external bit as false and sends its chosen bit to the leaf. -/
def sharedBit : Problem pairLayout (fun _ => Bool) (fun _ => Bool) where
  read t y := if t then y else false
  send _ _ y := y
  fee _ _ := 0

/-- Giving the two bags the same depth would break the orientation. -/
theorem pair_ordered :
    pairLayout.Ordered ∧ ¬ ({ pairLayout with depth := fun _ => 0 }).Ordered := by
  constructor
  · intro t h
    cases t with
    | false => exact (h rfl).elim
    | true => exact Nat.zero_lt_one
  · exact fun h => Nat.lt_irrefl 0 (h true (by decide))

/-- A parent and its child must agree on the shared bit. -/
theorem shared_bit_linked :
    sharedBit.Linked false (fun _ => true) ∧ ¬ sharedBit.Linked false id := by
  constructor
  · exact ⟨rfl, by intro t h; cases t; exact (h rfl).elim; rfl⟩
  · exact fun h => Bool.false_ne_true (h.2 true (by decide)).symm

/-- Both assignments of the shared bit minimize the cost. The other external input fails. -/
theorem shared_bit_values :
    sharedBit.entry false false = 0 ∧ sharedBit.entry false true = ⊤ := by
  simp [Problem.entry, Problem.sweep, Problem.update, Problem.score, Problem.child,
    sharedBit, pairLayout, Fintype.univ_bool, filter_insert, filter_singleton]

/-- Every local row occurs in an optimal assignment of these two bags. -/
theorem shared_bit_stored (t y : Bool) : y ∈ sharedBit.stored t := by
  cases t <;> cases y <;>
    simp [Problem.stored, Problem.entry, Problem.sweep, Problem.update, Problem.score,
      Problem.child, sharedBit, pairLayout, Fintype.univ_bool, filter_insert, filter_singleton]

/-- The finite search preserves both ties and returns no combination at infinity. -/
theorem shared_bit_choices :
    (fun _ => false) ∈ sharedBit.assemble false ∧
    (fun _ => true) ∈ sharedBit.assemble false ∧
    sharedBit.assemble true = ∅ := by
  have h (b : Bool) : (fun _ => b) ∈ sharedBit.assemble false := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => shared_bit_stored _ _, rfl, ?_⟩
    intro u hu
    cases u with
    | false => exact (hu rfl).elim
    | true => rfl
  refine ⟨h false, h true, eq_empty_iff_forall_notMem.mpr ?_⟩
  exact fun _ he => Bool.false_ne_true (mem_filter.mp he).2.1

end Examples

namespace Layout

variable [Fintype T] (P : Layout T)

/-- A uniform allowance for descending from the current bag, including that bag. -/
def remaining (t : T) : ℕ := univ.sup P.depth + 1 - P.depth t

/-- The current bag always fits in the recursive allowance. -/
theorem remaining_pos (t : T) : 0 < P.remaining t := by
  have h : P.depth t ≤ univ.sup P.depth := le_sup (mem_univ t)
  unfold remaining
  omega

/-- An actual child strictly reduces the number of available layers. -/
theorem remaining_lt (h : P.Ordered) {u : T} (hu : u ≠ P.root) :
    P.remaining u < P.remaining (P.parent u) := by
  have hle : P.depth u ≤ univ.sup P.depth := le_sup (mem_univ u)
  have hl := h u hu
  unfold remaining
  omega

end Layout

namespace Problem

variable {P : Layout T} (A : Problem P Y Z)
variable [DecidableEq T] [Fintype T] [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Z t)]

/-- The value update reads only the entries of immediate children. -/
theorem update_congr {t : T} {D E : ∀ u, Z u → Value}
    (h : ∀ u, u ≠ P.root → P.parent u = t → D u = E u) :
    A.update D t = A.update E t := by
  funext σ
  apply inf_congr rfl
  intro y _
  rw [score, score]
  apply congrArg (A.fee t y + ·)
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u ≠ P.root ∧ P.parent u = t
  · simp only [child, dif_pos hu, h u hu.1 hu.2]
  · simp only [child, dif_neg hu]

/-- Once the sweep covers the subtree, further sweeps cannot change the answer. -/
theorem sweep_stable (ho : P.Ordered) (n m : ℕ) (t : T)
    (hn : P.remaining t ≤ n) (hm : P.remaining t ≤ m) :
    A.sweep n t = A.sweep m t := by
  induction n generalizing m t with
  | zero => exact ((P.remaining_pos t).not_ge hn).elim
  | succ n ih =>
    cases m with
    | zero => exact ((P.remaining_pos t).not_ge hm).elim
    | succ m =>
      rw [sweep, sweep]
      apply A.update_congr
      rintro u hu rfl
      have h := P.remaining_lt ho hu
      exact ih m u (by omega) (by omega)

/-- Theorem E.6. The computed tables satisfy the min-plus recurrence with all child inputs
obtained by restricting the current row. -/
theorem entry_eq (ho : P.Ordered) (t : T) (σ : Z t) :
    A.entry t σ =
      (univ.filter fun y : Y t => A.read t y = σ).inf (A.score A.entry t) := by
  change A.sweep (P.remaining t) t σ = A.update A.entry t σ
  rw [A.sweep_stable ho _ (P.remaining t + 1) t le_rfl (Nat.le_succ _), sweep]
  refine congrFun (A.update_congr ?_) σ
  rintro u hu rfl
  exact A.sweep_stable ho _ _ u (P.remaining_lt ho hu).le le_rfl

/-- Local inequality for a given bag assignment. -/
theorem entry_le_score (ho : P.Ordered) (t : T) (y : Y t) :
    A.entry t (A.read t y) ≤ A.score A.entry t y := by
  rw [A.entry_eq ho]
  exact Finset.inf_le (mem_filter.mpr ⟨mem_univ _, rfl⟩)

/-- Storage tests both finiteness and optimality, including ties. -/
theorem mem_stored_iff {t : T} {y : Y t} :
    y ∈ A.stored t ↔ A.entry t (A.read t y) ≠ ⊤ ∧
      A.score A.entry t y = A.entry t (A.read t y) := by
  simp only [stored, mem_filter, mem_univ, true_and]

/-- A queried separator has a stored choice exactly at finite values. -/
theorem exists_stored_iff (ho : P.Ordered) (t : T) (σ : Z t) :
    (∃ y ∈ A.stored t, A.read t y = σ) ↔ A.entry t σ ≠ ⊤ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (A.mem_stored_iff.mp hy).1
  · intro h
    have hh := (Finset.inf_le_iff (lt_top_iff_ne_top.mpr h)).mp (A.entry_eq ho t σ).ge
    obtain ⟨y, hy, hle⟩ := hh
    have he := (mem_filter.mp hy).2
    subst σ
    exact ⟨y, A.mem_stored_iff.mpr ⟨h, le_antisymm hle (A.entry_le_score ho t y)⟩, rfl⟩

/-- An optimal row of finite value passes a feasible input to every child. -/
theorem child_finite {u : T} (hu : u ≠ P.root) {y : Y (P.parent u)}
    (hy : y ∈ A.stored (P.parent u)) : A.entry u (A.send u hu y) ≠ ⊤ := by
  obtain ⟨hf, he⟩ := A.mem_stored_iff.mp hy
  have hs : A.score A.entry (P.parent u) y ≠ ⊤ := he.symm ▸ hf
  have hsum := (WithTop.add_ne_top.mp hs).2
  have hchild := WithTop.sum_ne_top.mp hsum u (mem_univ u)
  rw [child, dif_pos ⟨hu, rfl⟩] at hchild
  exact hchild

/-- Assembly checks the stored local choices and every shared input, without quotienting ties. -/
theorem mem_assemble_iff {σ : Z P.root} {x : ∀ t, Y t} :
    x ∈ A.assemble σ ↔ (∀ t, x t ∈ A.stored t) ∧ A.Linked σ x :=
  mem_filter.trans (and_congr_left' Fintype.mem_piFinset)

end Problem

namespace Problem

variable {P : Layout T}

/-- A table has one row per pair of bag and shared input. There is no implied
inhabitedness assumption on any of the separator types. -/
abbrev Table (Z : T → Type w) := Finset ((Σ t, Z t) × Value)

variable [DecidableEq T] [∀ t, DecidableEq (Z t)]

/-- Read one value from the materialized table, returning infinity on a missing key. -/
def lookup (s : Table Z) (t : T) (σ : Z t) : Value :=
  (s.filter fun p => p.1 = ⟨t, σ⟩).inf Prod.snd

variable [Fintype T] [∀ t, Fintype (Z t)]

/-- Materialize every value in a single bottom-up sweep. -/
def tabulate (D : ∀ t, Z t → Value) : Table Z :=
  (univ : Finset (Σ t, Z t)).image fun k => (k, D k.1 k.2)

/-- All separator queries survive tabulation, including entries at infinity. -/
theorem lookup_tabulate (D : ∀ t, Z t → Value) : lookup (tabulate D) = D := by
  funext t σ
  apply le_antisymm
  · unfold lookup
    refine Finset.inf_le (b := (⟨t, σ⟩, D t σ)) ?_
    refine mem_filter.mpr ⟨?_, rfl⟩
    exact mem_image.mpr ⟨(⟨t, σ⟩ : Σ t, Z t), mem_univ _, rfl⟩
  · apply Finset.le_inf
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨k, _, rfl⟩ := mem_image.mp hp
    change k = ⟨t, σ⟩ at he
    subst k
    exact le_rfl

variable (A : Problem P Y Z) [∀ t, Fintype (Y t)]

/-- Finite dynamic program. Each round looks up child values in the preceding finite
table. The round count depends only on the depth of the rooted tree. -/
def compute : ℕ → Table Z
  | 0 => tabulate fun _ _ => ⊤
  | n + 1 => tabulate (A.update (lookup (compute n)))

/-- The finite table computation implements the recursive sweep. -/
theorem lookup_compute (n : ℕ) : lookup (A.compute n) = A.sweep n := by
  induction n with
  | zero => exact lookup_tabulate _
  | succ n ih => rw [compute, lookup_tabulate, ih, sweep]

/-- One final table suffices for all local minimizers and for the value at the root. -/
theorem lookup_final (ho : P.Ordered) :
    lookup (A.compute (univ.sup P.depth + 1)) = A.entry := by
  rw [lookup_compute]
  funext t
  exact A.sweep_stable ho _ _ t (Nat.sub_le _ _) le_rfl

/-- Executable result of Theorem E.6. Retain each finite minimizing row and join the rows
on shared values. No assignment of an unrelated bag enters the minimization. -/
def solve (σ : Z P.root) : Value × Finset (∀ t, Y t) :=
  let D := lookup (A.compute (univ.sup P.depth + 1))
  let rows := fun t => univ.filter fun y : Y t =>
    D t (A.read t y) ≠ ⊤ ∧ A.score D t y = D t (A.read t y)
  (D P.root σ, (Fintype.piFinset rows).filter (A.Linked σ))

/-- Interface between materialized finite computations and the root optimality proofs. -/
theorem solve_eq (ho : P.Ordered) (σ : Z P.root) :
    A.solve σ = (A.entry P.root σ, A.assemble σ) := by
  unfold solve
  rw [A.lookup_final ho]
  rfl

end Problem

end SHIGURE.TreeOptimization
