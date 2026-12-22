import Formal.SHIGURE.Part7.ChangePathsCosts.TreeOptimization

/-! # Exact root value and all minimizing combinations (Theorem E.6)

## Implementation notes

An assignment supplies one local row per bag. For linked rows, summing the local
min-plus inequalities counts each non-root message once on each side. Finiteness
is proved before cancellation. Equality in the sum is equivalent to equality at
every bag, which preserves every tied optimum. For existence we follow one branch
of each finite minimizer set down the tree in a proof only. The executable procedure
`Problem.solve` keeps all choices, without an arbitrary ordering of the value types.
-/

namespace SHIGURE.TreeOptimization

open Finset

universe u v w
variable {T : Type u} {Y : T → Type v} {Z : T → Type w}
  [DecidableEq T] [Fintype T]

/-- In a finite sum of finite upper bounds, equality forces each bound to be tight. -/
private theorem tight_of_sum_eq {f g : T → Value} (hle : ∀ t, f t ≤ g t)
    (hfin : ∀ t, g t ≠ ⊤) (he : ∑ t, f t = ∑ t, g t) (t : T) : f t = g t := by
  refine le_antisymm (hle t) ?_
  have hrest : ∑ i ∈ univ.erase t, g i ≠ ⊤ :=
    WithTop.sum_ne_top.mpr fun i _ => hfin i
  apply WithTop.le_of_add_le_add_right hrest
  rw [add_sum_erase _ _ (mem_univ t), ← he, ← add_sum_erase _ f (mem_univ t)]
  exact add_le_add le_rfl (sum_le_sum fun i _ => hle i)

namespace Problem

variable {P : Layout T} (A : Problem P Y Z)
variable [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Z t)]
variable {σ : Z P.root} {x : ∀ t, Y t}

/-- On a legal combination even the table entries used at intermediate bags are finite. -/
theorem entry_finite_of_linked (ho : P.Ordered) (hx : A.Linked σ x)
    (hf : A.total x ≠ ⊤) (t : T) : A.entry t (A.read t (x t)) ≠ ⊤ := by
  suffices h : ∀ n t, P.remaining t ≤ n → A.entry t (A.read t (x t)) ≠ ⊤ from
    h _ t le_rfl
  intro n
  induction n with
  | zero => exact fun t hn => ((P.remaining_pos t).not_ge hn).elim
  | succ n ih =>
    intro t hn
    apply ne_top_of_le_ne_top _ (A.entry_le_score ho t (x t))
    refine WithTop.add_ne_top.mpr ⟨WithTop.sum_ne_top.mp hf t (mem_univ _), ?_⟩
    refine WithTop.sum_ne_top.mpr fun u _ => ?_
    by_cases hu : u ≠ P.root ∧ P.parent u = t
    · obtain ⟨hu, rfl⟩ := hu
      have hlt := P.remaining_lt ho hu
      rw [A.child_of_parent A.entry _ ⟨hu, rfl⟩]
      exact (hx.2 u hu) ▸ ih u (by omega)
    · rw [A.child_eq_zero A.entry _ hu]
      exact WithTop.coe_ne_top

/-- Summing all local scores charges the local fees once and repeats each non-root message
at precisely its parent, for the same separator value. -/
theorem sum_score (hx : A.Linked σ x) :
    (∑ t, A.score A.entry t (x t)) = A.total x +
      ∑ u ∈ univ.erase P.root, A.entry u (A.read u (x u)) := by
  simp only [score_eq_fee_add, sum_add_distrib, total_eq_sum]
  apply congrArg ((∑ t, A.fee t (x t)) + ·)
  rw [sum_comm, ← sum_erase_add _ _ (mem_univ P.root)]
  have hr : ∑ t, A.child A.entry t (x t) P.root = 0 :=
    sum_eq_zero fun t _ => A.child_eq_zero A.entry (x t) (fun h => h.1 rfl)
  rw [hr, add_zero]
  refine sum_congr rfl fun u hu => ?_
  have hne := (mem_erase.mp hu).1
  rw [sum_eq_single (P.parent u)]
  · rw [A.child_of_parent A.entry _ ⟨hne, rfl⟩, hx.2 u hne]
  · intro t _ ht
    exact A.child_eq_zero A.entry _ (fun h => ht h.2.symm)
  · simp

/-- Separating the root leaves exactly the repeated non-root messages. -/
theorem sum_entry (hx : A.Linked σ x) :
    (∑ t, A.entry t (A.read t (x t))) = A.entry P.root σ +
      ∑ u ∈ univ.erase P.root, A.entry u (A.read u (x u)) := by
  rw [← hx.1]
  exact (add_sum_erase _ (fun u => A.entry u (A.read u (x u))) (mem_univ P.root)).symm

/-- Lower bound on the cost of every linked assignment, including infeasible ones. -/
theorem entry_le_total (ho : P.Ordered) (hx : A.Linked σ x) :
    A.entry P.root σ ≤ A.total x := by
  by_cases hf : A.total x = ⊤
  · rw [hf]
    exact le_top
  have h : (∑ t, A.entry t (A.read t (x t))) ≤ ∑ t, A.score A.entry t (x t) :=
    sum_le_sum fun t _ => A.entry_le_score ho t (x t)
  rw [A.sum_entry hx, A.sum_score hx] at h
  exact WithTop.le_of_add_le_add_right
    (WithTop.sum_ne_top.mpr fun t _ => A.entry_finite_of_linked ho hx hf t) h

/-- The assembled choices are feasible and attain the root value. -/
theorem assembled_optimal (h : x ∈ A.assemble σ) :
    A.Linked σ x ∧ A.total x ≠ ⊤ ∧ A.total x = A.entry P.root σ := by
  obtain ⟨hs, hx⟩ := A.mem_assemble_iff.mp h
  have hf (t : T) := (A.mem_stored_iff.mp (hs t)).1
  have he (t : T) := (A.mem_stored_iff.mp (hs t)).2
  refine ⟨hx, WithTop.sum_ne_top.mpr ?_, ?_⟩
  · intro t _
    have hfinite : A.score A.entry t (x t) ≠ ⊤ := (he t).symm ▸ hf t
    exact (WithTop.add_ne_top.mp hfinite).1
  · have hsum : (∑ t, A.score A.entry t (x t)) = ∑ t, A.entry t (A.read t (x t)) :=
      sum_congr rfl fun t _ => he t
    rw [A.sum_score hx, A.sum_entry hx] at hsum
    exact WithTop.add_right_cancel (WithTop.sum_ne_top.mpr fun t _ => hf t) hsum

/-- Conversely every minimizing linked assignment uses a stored choice at every bag. -/
theorem mem_assemble_iff_optimal (ho : P.Ordered) :
    x ∈ A.assemble σ ↔ A.Linked σ x ∧ A.total x ≠ ⊤ ∧ A.total x = A.entry P.root σ := by
  refine ⟨A.assembled_optimal, ?_⟩
  rintro ⟨hx, hf, he⟩
  have hsum : (∑ t, A.entry t (A.read t (x t))) = ∑ t, A.score A.entry t (x t) := by
    rw [A.sum_entry hx, A.sum_score hx, he]
  have hfin : (∑ t, A.score A.entry t (x t)) ≠ ⊤ := by
    rw [← hsum]
    exact WithTop.sum_ne_top.mpr fun t _ => A.entry_finite_of_linked ho hx hf t
  refine A.mem_assemble_iff.mpr ⟨fun t => A.mem_stored_iff.mpr
    ⟨A.entry_finite_of_linked ho hx hf t, ?_⟩, hx⟩
  exact (tight_of_sum_eq (fun j => A.entry_le_score ho j (x j))
    (fun j => WithTop.sum_ne_top.mp hfin j (mem_univ j)) hsum t).symm

/-- Proof-only representative of one nonempty finite set of stored choices. -/
private noncomputable def pick (ho : P.Ordered) (t : T) (s : Z t) (hs : A.entry t s ≠ ⊤) :
    {y : Y t // y ∈ A.stored t ∧ A.read t y = s} :=
  Classical.indefiniteDescription _ ((A.exists_stored_iff ho t s).mpr hs)

/-- A root reads the external input. Each other bag receives the value sent
by its parent, which has strictly smaller depth. -/
private noncomputable def selectRow (ho : P.Ordered) (σ : Z P.root)
    (hf : A.entry P.root σ ≠ ⊤) (t : T)
    (above : ∀ u, P.depth u < P.depth t → {y : Y u // y ∈ A.stored u}) :
    {y : Y t // y ∈ A.stored t} :=
  if h : t = P.root then
    let row := A.pick ho t (h.symm ▸ σ) (by subst t; exact hf)
    ⟨row.1, row.2.1⟩
  else
    let p := above (P.parent t) (ho t h)
    let row := A.pick ho t (A.send t h p.1) (A.child_finite h p.2)
    ⟨row.1, row.2.1⟩

/-- To prove nonemptiness, choose by induction on depth. The explicit
well-founded recursor makes the choice at each bag depend only on rows at
smaller depths. The computation of all combinations uses `assemble`. -/
private noncomputable def selected (ho : P.Ordered) (σ : Z P.root)
    (hf : A.entry P.root σ ≠ ⊤) (t : T) : {y : Y t // y ∈ A.stored t} :=
  (measure P.depth).wf.fix (C := fun u => {y : Y u // y ∈ A.stored u})
    (A.selectRow ho σ hf) t

/-- The induction satisfies the same local choice rule at every bag. -/
private theorem selected_eq (ho : P.Ordered) (σ : Z P.root)
    (hf : A.entry P.root σ ≠ ⊤) (t : T) :
    A.selected ho σ hf t = A.selectRow ho σ hf t (fun u _ => A.selected ho σ hf u) :=
  WellFounded.fix_eq (measure P.depth).wf (C := fun u => {y : Y u // y ∈ A.stored u})
    (A.selectRow ho σ hf) t

/-- The choices used in the existence proof agree at every separator. -/
private theorem selected_linked (ho : P.Ordered) (σ : Z P.root)
    (hf : A.entry P.root σ ≠ ⊤) :
    A.Linked σ (fun t => (A.selected ho σ hf t).1) := by
  constructor
  · change A.read P.root (A.selected ho σ hf P.root).1 = σ
    rw [selected_eq, selectRow, dif_pos rfl]
    exact (A.pick ho _ σ hf).2.2
  · intro t ht
    change A.read t (A.selected ho σ hf t).1 =
      A.send t ht (A.selected ho σ hf (P.parent t)).1
    rw [selected_eq, selectRow, dif_neg ht]
    let p := A.selected ho σ hf (P.parent t)
    exact (A.pick ho t (A.send t ht p.1) (A.child_finite ht p.2)).2.2

/-- At the root, finite value is equivalent to the existence of an assembled assignment. -/
theorem assemble_nonempty_iff (ho : P.Ordered) (σ : Z P.root) :
    (A.assemble σ).Nonempty ↔ A.entry P.root σ ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨_, hf, he⟩ := A.assembled_optimal hx
    exact he ▸ hf
  · intro hf
    exact ⟨_, A.mem_assemble_iff.mpr ⟨fun t => (A.selected ho σ hf t).2,
      A.selected_linked ho σ hf⟩⟩

/-- An infinite minimum holds exactly when no admissible combination exists. -/
theorem entry_eq_top_iff (ho : P.Ordered) (σ : Z P.root) :
    A.entry P.root σ = ⊤ ↔ ¬ ∃ x, A.Linked σ x ∧ A.total x ≠ ⊤ := by
  constructor
  · rintro he ⟨x, hx, hf⟩
    exact ne_top_of_le_ne_top hf (A.entry_le_total ho hx) he
  · intro h
    by_contra hf
    apply h
    obtain ⟨x, hx⟩ := (A.assemble_nonempty_iff ho σ).mpr hf
    exact ⟨x, (A.assembled_optimal hx).1, (A.assembled_optimal hx).2.1⟩

/-- Theorem E.6, equality with the minimum over all rows satisfying the separator tests.
Only the proof uses the global product on the right. -/
theorem entry_eq_inf (ho : P.Ordered) (σ : Z P.root) :
    A.entry P.root σ = (univ.filter (A.Linked σ)).inf A.total := by
  refine le_antisymm (Finset.le_inf fun _ hx =>
    A.entry_le_total ho (mem_filter.mp hx).2) ?_
  by_cases h : A.entry P.root σ = ⊤
  · exact h.symm ▸ le_top
  obtain ⟨x, hx⟩ := (A.assemble_nonempty_iff ho σ).mpr h
  obtain ⟨hl, _, he⟩ := A.assembled_optimal hx
  exact Finset.inf_le_of_le (mem_filter.mpr ⟨mem_univ x, hl⟩) he.le

variable [∀ t, Fintype (Z t)]

/-- Soundness and completeness of the materialized solver, with every tied minimum. -/
theorem solve_spec (ho : P.Ordered) (σ : Z P.root) :
    (A.solve σ).1 = (univ.filter (A.Linked σ)).inf A.total ∧
      (∀ x, x ∈ (A.solve σ).2 ↔
        A.Linked σ x ∧ A.total x ≠ ⊤ ∧ A.total x = (A.solve σ).1) ∧
      ((A.solve σ).2.Nonempty ↔ (A.solve σ).1 ≠ ⊤) := by
  rw [A.solve_eq ho]
  exact ⟨A.entry_eq_inf ho σ, fun _ => A.mem_assemble_iff_optimal ho, A.assemble_nonempty_iff ho σ⟩

end Problem

end SHIGURE.TreeOptimization
