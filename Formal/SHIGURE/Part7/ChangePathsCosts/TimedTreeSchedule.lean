import Formal.SHIGURE.Part7.ChangePathsCosts.TreeBacktrack

/-! # A single minimization per bag in Theorem E.6

## Implementation notes

In a timed path problem, the rows of a bag can be much larger than its separator.
Each child is finished by the time its parent is processed, so we can minimize
over the rows of a bag once. We retain the same materialized separator table as
`Problem.compute`, then use `joinFromRoot` to read back all ties.

Computing the direction of the tree from simple paths is independent of the row
values. The two finite graphs of the parent and depth functions are constructed
before any lookups. This also avoids enumerating the same simple paths inside
the filters on the timed variables. The last theorem compares the entire output
with `optimize`, including the reconstructed assignments on the original variables.
-/

namespace SHIGURE.TreeOptimization

namespace Problem

open Finset

universe u v w

variable {T : Type u} [DecidableEq T] [Fintype T] {P : Layout T}
    {Y : T → Type v} {Z : T → Type w}
    [∀ t, Fintype (Y t)] [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]
    (A : Problem P Y Z)

/-- Initialize every entry at infinity. At round `m + 1`, perform the local
minimization only at the bags with exactly that many layers left. -/
def scheduled : ℕ → Table Z
  | 0 => tabulate fun _ _ => ⊤
  | m + 1 =>
    let D := lookup (scheduled m)
    tabulate fun t => if P.remaining t = m + 1 then A.update D t else D t

/-- After its assigned round every input of the bag has its final value. -/
theorem lookup_scheduled (ho : P.Ordered) (m : ℕ) (t : T) (ht : P.remaining t ≤ m) :
    lookup (A.scheduled m) t = A.entry t := by
  induction m generalizing t with
  | zero => exact ((P.remaining_pos t).not_ge ht).elim
  | succ m ih =>
    rw [scheduled, lookup_tabulate]
    split
    · rename_i he
      have children := A.update_congr (t := t) (D := lookup (A.scheduled m)) (E := A.entry)
        (by
          rintro u hu rfl
          exact ih u (by have := P.remaining_lt ho hu; omega))
      rw [children]
      funext σ
      exact (A.entry_eq ho t σ).symm
    · exact ih t (by omega)

/-- The scheduled sweep and the original simultaneous updates agree on all
separator inputs when the deepest level has been processed. -/
theorem scheduled_final (ho : P.Ordered) :
    lookup (A.scheduled (univ.sup P.depth + 1)) = A.entry := by
  funext t
  exact A.lookup_scheduled ho _ t (Nat.sub_le _ _)

variable [∀ t, DecidableEq (Y t)]

/-- Use the scheduled minimum to select all finite minimizers, then extend
partial assignments from the root down. -/
def solveScheduled (ho : P.Ordered) (σ : Z P.root) : Value × Finset (∀ t, Y t) :=
  let D := lookup (A.scheduled (univ.sup P.depth + 1))
  let keep := fun t => univ.filter fun y : Y t =>
    D t (A.read t y) ≠ ⊤ ∧ A.score D t y = D t (A.read t y)
  (D P.root σ, A.joinFromRoot ho keep σ)

/-- Scheduling changes neither the value nor any of the tied choices,
including the empty case. -/
theorem solveScheduled_eq (ho : P.Ordered) (σ : Z P.root) :
    A.solveScheduled ho σ = A.solve σ := by
  rw [A.solve_eq ho]
  unfold solveScheduled
  rw [A.scheduled_final ho]
  exact congrArg (Prod.mk _) (A.joinFromRoot_eq ho A.stored σ)

end Problem

open Finset SimpleGraph

universe z

variable {T : Type u} [DecidableEq T] [Fintype T] {A : Type v}

/-- Materialize the graph of a function, indexed by the finite vertex type. -/
private def table (f : T → A) : Finset (T × A) :=
  univ.map ⟨fun t => (t, f t), fun _ _ h => congrArg Prod.fst h⟩

omit [DecidableEq T] in
/-- Reading at a fixed vertex determines both entries of a row. -/
private theorem agrees (f : T → A) (i : T) {p : T × A} (hp : p ∈ table f) (e : p.1 = i) :
    p = (i, f i) := by
  obtain ⟨j, _, rfl⟩ := mem_map.mp hp
  exact congrArg (fun t => (t, f t)) e

omit [DecidableEq T] in
/-- Every vertex occurs exactly once in the stored graph. -/
private theorem present (f : T → A) (i : T) :
    ∃! p, p ∈ table f ∧ p.1 = i :=
  ⟨(i, f i), ⟨mem_map.mpr ⟨i, mem_univ _, rfl⟩, rfl⟩, fun _ hp => agrees f i hp.1 hp.2⟩

/-- Read a value from a previously computed graph. -/
private def fetch (f : T → A) (s : Finset (T × A)) (h : s = table f) (i : T) : A :=
  (s.choose (fun p => p.1 = i) (by rw [h]; exact present f i)).2

/-- Looking up every entry gives back the original function. -/
private theorem fetch_table (f : T → A) : fetch f (table f) rfl = f := by
  funext i
  exact congrArg Prod.snd (agrees f i (choose_mem _ _ (present f i))
    (choose_property _ _ (present f i)))

/-- Store the parent and depth tables before evaluating rows of bags. -/
def Layout.tabulated (P : Layout T) : Layout T :=
  let u := table P.parent
  let v := table P.depth
  ⟨P.root, fetch P.parent u rfl, fetch P.depth v rfl⟩

/-- The stored orientation is equal as a layout to the original. -/
theorem Layout.tabulated_eq (P : Layout T) : P.tabulated = P := by
  simp only [Layout.tabulated, fetch_table]

variable {I : Type v} [DecidableEq I] [Fintype I] {X : I → Type w}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Q : Type z} [Fintype Q] (F : Q → TreeOptimization.Term X)
    {H : SimpleGraph T} [DecidableRel H.Adj] (hG : H.IsTree) (r : T)
    (B : T → Finset I) (hr : ∀ i, (H.induce {t | i ∈ B t}).Connected)
    (site : Q → T) (hs : ∀ q, (F q).support ⊆ B (site q))

/-- Run on a chosen representation of the same orientation. The equality serves only
to transfer the proofs needed by the downward join and by gluing. -/
private def fromLayout (P : Layout T) (h : P = orient hG r) :
    Value × Finset (∀ i, X i) :=
  let A := bagProblem P B (bagFee F B site hs)
  let ho : P.Ordered := h.symm ▸ orient_ordered hG r
  let σ := emptyInput X P B
  let out := A.solveScheduled ho σ
  let link (y : {y // y ∈ out.2}) :
      (bagProblem (orient hG r) B (bagFee F B site hs)).Linked
        (emptyInput X (orient hG r) B) y.val := by
    subst P
    exact ((A.solve_spec ho σ).2.1 y.val).mp
      (by rw [← A.solveScheduled_eq ho σ]; exact y.property) |>.1
  (out.1, out.2.attach.image fun y => glue hG r hr (link y))

/-- The scheduled minimum and every minimizing assignment on the original variables. -/
def optimizeScheduled : Value × Finset (∀ i, X i) :=
  fromLayout F hG r B hr site hs (orient hG r).tabulated (Layout.tabulated_eq _)

/-- The stored orientation and scheduling give exactly the original minimum and winners. -/
theorem optimizeScheduled_eq :
    optimizeScheduled F hG r B hr site hs = optimize F hG r B hr site hs := by
  have he (P : Layout T) (h : P = orient hG r) :
      fromLayout F hG r B hr site hs P h = optimize F hG r B hr site hs := by
    subst P
    let A := bagProblem (orient hG r) B (bagFee F B site hs)
    let σ := emptyInput X (orient hG r) B
    have eq := A.solveScheduled_eq (orient_ordered hG r) σ
    apply Prod.ext
    · change (A.solveScheduled (orient_ordered hG r) σ).1 = (A.solve σ).1
      exact congrArg Prod.fst eq
    · ext x
      rw [mem_optimize_iff_rows]
      unfold fromLayout
      rw [mem_image]
      constructor
      · rintro ⟨y, _, rfl⟩
        rw [family_glue]
        rw [← eq]
        exact y.property
      · intro hx
        have hmem : family B x ∈ (A.solveScheduled (orient_ordered hG r) σ).2 := by
          rw [eq]
          exact hx
        exact ⟨⟨_, hmem⟩, mem_attach _ _, glue_family hG r hr _ x⟩
  exact he _ _

end SHIGURE.TreeOptimization
