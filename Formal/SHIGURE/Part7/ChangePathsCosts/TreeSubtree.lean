import Formal.SHIGURE.Part7.ChangePathsCosts.TreeLayout
import Formal.SHIGURE.Part7.ChangePathsCosts.TreeOptimality

/-! # Meaning of each separator table on its whole subtree (Theorem E.6)

## Implementation notes

The subtree at t consists of the nodes whose unique path to the original root contains t.
Restricting to these nodes drops the incoming parent edge at t but retains its separator
as the external input. No other parent edge changes. We compare every finite sweep and
then apply the optimality theorem to this restricted problem.
-/

namespace SHIGURE.TreeOptimization

open Finset SimpleGraph

universe u v w
variable {T : Type u} [Fintype T] [DecidableEq T] {G : SimpleGraph T}
    [DecidableRel G.Adj] (hG : G.IsTree) (r t : T)

/-- Membership in the rooted subtree is decided by one path support test. -/
def descendants : Finset T :=
  univ.filter fun u => t ∈ (towardRoot hG r u).val.support

/-- A node belongs to its own subtree. -/
def subtreeRoot : descendants hG r t :=
  ⟨t, mem_filter.mpr ⟨mem_univ _, (towardRoot hG r t).val.start_mem_support⟩⟩

/-- The parent path is the remaining tail of a nontrivial path to the root. -/
theorem towardRoot_support {u : T} (hu : u ≠ r) :
    (towardRoot hG r u).val.support =
      u :: (towardRoot hG r ((orient hG r).parent u)).val.support := by
  have aux {a b : T} (p : G.Walk a b) (hp : p.IsPath) (hne : a ≠ b) :
      p.support = a :: (towardRoot hG b p.snd).val.support := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons _ _ =>
      rw [Walk.snd_cons, towardRoot_eq hG _ hp.of_cons, Walk.support_cons]
  exact aux _ (towardRoot hG r u).property hu

/-- The parent of the chosen subtree root lies outside the subtree. -/
theorem parent_notMem_descendants (ht : t ≠ r) :
    (orient hG r).parent t ∉ descendants hG r t := by
  have hn := (towardRoot hG r t).property.support_nodup
  rw [towardRoot_support hG r ht, List.nodup_cons] at hn
  exact fun h => hn.1 (mem_filter.mp h).2

/-- No child of a descendant is lost by restricting the tree. -/
theorem mem_descendants_of_parent {u : T} (hu : u ≠ r)
    (hp : (orient hG r).parent u ∈ descendants hG r t) :
    u ∈ descendants hG r t := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [towardRoot_support hG r hu]
  exact List.mem_cons_of_mem _ (mem_filter.mp hp).2

/-- Proper descendants retain exactly their original parent within the subtree. -/
theorem parent_mem_descendants {u : descendants hG r t} (hu : u ≠ subtreeRoot hG r t) :
    u.val ≠ r ∧ (orient hG r).parent u.val ∈ descendants hG r t := by
  have hmem := (mem_filter.mp u.property).2
  have hne : u.val ≠ r := by
    intro he
    rw [he, towardRoot_eq hG r Walk.IsPath.nil, Walk.mem_support_nil_iff] at hmem
    exact hu (Subtype.ext (he.trans hmem.symm))
  rw [towardRoot_support hG r hne, List.mem_cons] at hmem
  exact ⟨hne, mem_filter.mpr ⟨mem_univ _,
    hmem.resolve_left fun h => hu (Subtype.ext h.symm)⟩⟩

/-- Restrict the original orientation to all descendants of t. -/
def subtreeLayout : Layout (descendants hG r t) where
  root := subtreeRoot hG r t
  parent u := if h : u = subtreeRoot hG r t then u else
    ⟨(orient hG r).parent u.val, (parent_mem_descendants hG r t h).2⟩
  depth u := (orient hG r).depth u.val

/-- The parent of each non-root node in the restriction has the same original name. -/
theorem subtree_parent {u : descendants hG r t} (hu : u ≠ subtreeRoot hG r t) :
    ((subtreeLayout hG r t).parent u).val = (orient hG r).parent u.val := by
  simp only [subtreeLayout, dif_neg hu]

/-- The original depth function still orders the restricted tree. -/
theorem subtree_ordered : (subtreeLayout hG r t).Ordered := by
  intro u hu
  change (orient hG r).depth ((subtreeLayout hG r t).parent u).val <
    (orient hG r).depth u.val
  rw [subtree_parent hG r t hu]
  exact orient_ordered hG r _ (parent_mem_descendants hG r t hu).1

variable {Y : T → Type v} {Z : T → Type w} (A : Problem (orient hG r) Y Z)

/-- Keep the original incoming separator at the new root for an arbitrary external query. -/
def subtreeProblem : Problem (subtreeLayout hG r t)
    (fun u => Y u.val) (fun u => Z u.val) where
  read u := A.read u.val
  send u hu y := A.send u.val (parent_mem_descendants hG r t hu).1
    ((subtree_parent hG r t hu) ▸ y)
  fee u := A.fee u.val

/-- A retained potential child contributes its original value to every local row. -/
theorem subtree_child (D : ∀ u, Z u → Value)
    (a b : descendants hG r t) (y : Y a.val) :
    (subtreeProblem hG r t A).child (fun u => D u.val) a y b = A.child D a.val y b.val := by
  by_cases h : b ≠ (subtreeLayout hG r t).root ∧ (subtreeLayout hG r t).parent b = a
  · obtain ⟨hb, rfl⟩ := h
    have hn := (parent_mem_descendants hG r t hb).1
    have he := subtree_parent hG r t hb
    rw [Problem.child_of_parent _ _ _ ⟨hb, rfl⟩, A.child_of_parent D _ ⟨hn, he.symm⟩]
    rfl
  · have horig : ¬(b.val ≠ (orient hG r).root ∧ (orient hG r).parent b.val = a.val) := by
      rintro ⟨hne, he⟩
      have hb : b ≠ subtreeRoot hG r t := by
        rintro rfl
        exact parent_notMem_descendants hG r t hne (he.symm ▸ a.property)
      exact h ⟨hb, Subtype.ext ((subtree_parent hG r t hb).trans he)⟩
    rw [Problem.child_eq_zero _ _ _ h, A.child_eq_zero D _ horig]

/-- Outside nodes contribute zero, so summing only over the subtree leaves scores unchanged. -/
theorem subtree_score (D : ∀ u, Z u → Value)
    (a : descendants hG r t) (y : Y a.val) :
    (subtreeProblem hG r t A).score (fun u => D u.val) a y = A.score D a.val y := by
  rw [Problem.score_eq_fee_add, Problem.score_eq_fee_add]
  apply congrArg (A.fee a.val y + ·)
  calc
    _ = ∑ b : descendants hG r t, A.child D a.val y b.val :=
      sum_congr rfl fun b _ => subtree_child hG r t A D a b y
    _ = ∑ b, A.child D a.val y b := by
      rw [sum_coe_sort]
      apply sum_subset (subset_univ _)
      intro u _ hu
      apply A.child_eq_zero
      rintro ⟨hne, he⟩
      exact hu (mem_descendants_of_parent hG r t hne (he.symm ▸ a.property))

variable [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Z t)]

/-- Restriction commutes with every finite stage, including the initial infinite table. -/
theorem subtree_sweep (n : ℕ) :
    (subtreeProblem hG r t A).sweep n = fun u : descendants hG r t => A.sweep n u.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a s
    rw [Problem.sweep_succ_apply, ih, Problem.sweep_succ_apply]
    exact inf_congr rfl fun y _ => subtree_score hG r t A (A.sweep n) a y

/-- Once both sweeps have stabilized, the subtree retains all the original entries. -/
theorem subtree_entries :
    (subtreeProblem hG r t A).entry = fun u : descendants hG r t => A.entry u.val := by
  funext u
  let m := (subtreeLayout hG r t).remaining u
  let n := (orient hG r).remaining u.val
  calc
    _ = (subtreeProblem hG r t A).sweep (m + n) u :=
      (subtreeProblem hG r t A).sweep_stable (subtree_ordered hG r t) m _ u
        le_rfl (Nat.le_add_right _ _)
    _ = A.sweep (m + n) u.val := by rw [subtree_sweep]
    _ = _ := A.sweep_stable (orient_ordered hG r) _ n u.val (Nat.le_add_left _ _) le_rfl

/-- The original table at t is the table at the root of its subtree. -/
theorem subtree_entry :
    (subtreeProblem hG r t A).entry (subtreeRoot hG r t) = A.entry t :=
  congrFun (subtree_entries hG r t A) (subtreeRoot hG r t)

/-- Restricting to a subtree preserves all tied minimizing rows. -/
theorem subtree_stored (u : descendants hG r t) :
    (subtreeProblem hG r t A).stored u = A.stored u.val := by
  ext y
  rw [Problem.mem_stored_iff, Problem.mem_stored_iff, subtree_entries, subtree_score]
  rfl

/-- Every global optimizer restricts to an optimizer at every induced separator input. -/
theorem subtree_assembled {σ : Z r} {x : ∀ u, Y u} (h : x ∈ A.assemble σ) :
    (fun u : descendants hG r t => x u.val) ∈
      (subtreeProblem hG r t A).assemble (A.read t (x t)) := by
  obtain ⟨hrows, hl⟩ := A.mem_assemble_iff.mp h
  refine (subtreeProblem hG r t A).mem_assemble_iff.mpr ⟨fun u => ?_, rfl, ?_⟩
  · rw [subtree_stored]
    exact hrows u.val
  · intro u hu
    have hne := (parent_mem_descendants hG r t hu).1
    have carry {a b : T} (e : a = b) : (e ▸ x a : Y b) = x b := by subst b; rfl
    change A.read u.val (x u.val) = A.send u.val hne
      ((subtree_parent hG r t hu) ▸ x ((subtreeLayout hG r t).parent u).val)
    rw [carry]
    exact hl.2 u.val hne

/-- Theorem E.6 at any separator. The computed value minimizes the cost over the entire
subtree, and the stored choices recover every finite minimizing assignment there. -/
theorem subtree_spec (σ : Z t) :
    let S := subtreeProblem hG r t A
    A.entry t σ = (univ.filter (S.Linked σ)).inf S.total ∧
    (∀ x, x ∈ S.assemble σ ↔ S.Linked σ x ∧ S.total x ≠ ⊤ ∧ S.total x = A.entry t σ) ∧
    ((S.assemble σ).Nonempty ↔ A.entry t σ ≠ ⊤) := by
  let S := subtreeProblem hG r t A
  have h := subtree_ordered hG r t
  rw [← subtree_entry hG r t A]
  exact ⟨S.entry_eq_inf h σ, fun _ => S.mem_assemble_iff_optimal h, S.assemble_nonempty_iff h σ⟩

/-- The only tree edge from the subtree to its complement is its root's parent edge. -/
theorem crossing_edge {a b : T} (ha : a ∈ descendants hG r t)
    (hb : b ∉ descendants hG r t) (hab : G.Adj a b) :
    a = t ∧ t ≠ r ∧ (orient hG r).parent t = b := by
  rcases (adj_iff_orient_parent hG r).mp hab with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have he : a = t := by
      by_contra hn
      have hsub : (⟨a, ha⟩ : descendants hG r t) ≠ subtreeRoot hG r t :=
        fun h => hn (congrArg Subtype.val h)
      exact hb (parent_mem_descendants hG r t hsub).2
    subst a
    exact ⟨rfl, h, rfl⟩
  · exact (hb (mem_descendants_of_parent hG r t h ha)).elim

variable {I : Type v} {B : T → Finset I} {i : I}

/-- Every variable occurring both inside and outside the subtree occurs at both ends of
the incoming parent edge. Thus the separator contains every required exterior value. -/
theorem shared_with_outside (hc : (G.induce {a | i ∈ B a}).Connected)
    {a b : T} (ha : a ∈ descendants hG r t) (hb : b ∉ descendants hG r t)
    (hia : i ∈ B a) (hib : i ∈ B b) :
    t ≠ r ∧ i ∈ B t ∧ i ∈ B ((orient hG r).parent t) := by
  have aux {a b : {u : T // i ∈ B u}} (p : (G.induce {u | i ∈ B u}).Walk a b) :
      a.val ∈ descendants hG r t → b.val ∉ descendants hG r t →
      t ≠ r ∧ i ∈ B t ∧ i ∈ B ((orient hG r).parent t) := by
    induction p with
    | nil => exact fun h hn => (hn h).elim
    | @cons a b c hab _ ih =>
      intro ha hc
      by_cases hb : b.val ∈ descendants hG r t
      · exact ih hb hc
      obtain ⟨he, hn, hp⟩ := crossing_edge hG r t ha hb (show G.Adj a.val b.val from hab)
      exact ⟨hn, he ▸ a.property, hp.symm ▸ b.property⟩
  obtain ⟨p⟩ := hc ⟨a, hia⟩ ⟨b, hib⟩
  exact aux p ha hb

/-- Distinct children of one bag have disjoint subtrees. -/
theorem siblings_disjoint {a b : T} (ha : a ≠ r) (hb : b ≠ r) (hab : a ≠ b)
    (he : (orient hG r).parent a = (orient hG r).parent b) :
    Disjoint (descendants hG r a) (descendants hG r b) := by
  have step {u v : T} (hv : u ∈ descendants hG r v) (hne : u ≠ v) :
      u ≠ r ∧ (orient hG r).parent u ∈ descendants hG r v :=
    parent_mem_descendants hG r v (u := ⟨u, hv⟩) (fun h => hne (congrArg Subtype.val h))
  suffices h : ∀ n u, (orient hG r).depth u ≤ n →
      u ∈ descendants hG r a → u ∈ descendants hG r b → False from
    disjoint_left.mpr fun {u} => h _ u le_rfl
  intro n
  induction n with
  | zero =>
    intro u hu h₁ h₂
    by_cases hua : u = a
    · subst u
      exact (orient_ordered hG r a ha).not_ge (hu.trans (Nat.zero_le _))
    exact (orient_ordered hG r u (step h₁ hua).1).not_ge (hu.trans (Nat.zero_le _))
  | succ n ih =>
    intro u hu h₁ h₂
    by_cases hua : u = a
    · subst u
      exact parent_notMem_descendants hG r b hb (he ▸ (step h₂ hab).2)
    by_cases hub : u = b
    · subst u
      exact parent_notMem_descendants hG r a ha (he.symm ▸ (step h₁ hab.symm).2)
    have hlt := orient_ordered hG r u (step h₁ hua).1
    exact ih _ (Nat.le_of_lt_succ (hlt.trans_le hu)) (step h₁ hua).2 (step h₂ hub).2

/-- Different child subtrees share only variables already present in their common parent.
Together with the preceding separator property, this accounts for all gluing equations. -/
theorem shared_by_siblings (hc : (G.induce {a | i ∈ B a}).Connected)
    {a b : T} (ha : a ≠ r) (hb : b ≠ r) (hab : a ≠ b)
    (he : (orient hG r).parent a = (orient hG r).parent b)
    {u v : T} (hu : u ∈ descendants hG r a) (hv : v ∈ descendants hG r b)
    (hiu : i ∈ B u) (hiv : i ∈ B v) :
    i ∈ B ((orient hG r).parent a) := by
  have hn : v ∉ descendants hG r a :=
    fun h => disjoint_left.mp (siblings_disjoint hG r ha hb hab he) h hv
  exact (shared_with_outside hG r a hc hu hn hiu hiv).2.2

end SHIGURE.TreeOptimization
