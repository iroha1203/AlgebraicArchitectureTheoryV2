import Formal.SHIGURE.Part7.ChangePathsCosts.TreeAssignments

/-! # Primitive relations and local rational costs in Theorem E.6

## Implementation notes

Each term may inspect only its support. Separate relations and costs are included by
`Term.relation` and `Term.price`, using disjoint index types if desired. A placement is a
function to bags, so a term is evaluated exactly once, even when several bags cover it.
All placements can be enumerated and the answer is independent of that choice.
The algorithm evaluates only local rows until the minimizing choices are joined.
The global enumeration `admissible` serves as a specification for that algorithm.
-/

namespace SHIGURE.TreeOptimization

open Finset SimpleGraph

universe u v w z
variable {I : Type v} {X : I → Type w} {Q : Type z} {T : Type u}

/-- One primitive constraint and cost, on exactly the named finite support. -/
structure Term (X : I → Type w) where
  /-- Variables inspected by this term. -/
  support : Finset I
  /-- A decidable relation on the restricted input. -/
  test : Row X support → Bool
  /-- A nonnegative rational fee on the same local input. -/
  fee : Row X support → ℚ≥0

namespace Term

/-- A pure primitive relation contributes zero on success. -/
def relation (S : Finset I) (p : Row X S → Bool) : Term X :=
  ⟨S, p, fun _ => 0⟩

/-- A pure cost term admits every assignment on its support. -/
def price (S : Finset I) (c : Row X S → ℚ≥0) : Term X :=
  ⟨S, fun _ => true, c⟩

/-- Projecting the variables of a relation and testing them evaluates its predicate. -/
theorem relation_test (S : Finset I) (p : Row X S → Bool) (x : ∀ i, X i) :
    (relation S p).test (onSet x (relation S p).support) = p (onSet x S) := rfl

/-- Relation terms never contribute a fee, even when their tests fail. -/
theorem relation_fee (S : Finset I) (p : Row X S → Bool) (y : Row X (relation S p).support) :
    (relation S p).fee y = 0 := rfl

/-- Projecting the variables of a price term evaluates the supplied local fee. -/
theorem price_fee (S : Finset I) (c : Row X S → ℚ≥0) (x : ∀ i, X i) :
    (price S c).fee (onSet x (price S c).support) = c (onSet x S) := rfl

/-- Failure costs infinity and a successful local test pays its specified fee. -/
def weight (f : Term X) (y : Row X f.support) : Value :=
  if f.test y then ↑(f.fee y) else ⊤

/-- Which rows of a relation are feasible is determined by the original test. -/
theorem relation_weight (S : Finset I) (p : Row X S → Bool) (y : Row X S) :
    (relation S p).weight y = if p y then 0 else ⊤ := by
  simp [weight, relation]

/-- Pure prices contribute their given rational value. -/
theorem price_weight (S : Finset I) (c : Row X S → ℚ≥0) (y : Row X S) :
    (price S c).weight y = ↑(c y) := rfl

variable [DecidableEq I] [∀ i, Fintype (X i)]

/-- Evaluate a terminating Boolean test on all the rows of its own finite support. -/
def acceptedRows (f : Term X) : Finset (Row X f.support) :=
  univ.filter fun y => f.test y = true

/-- The finite relation table and the original test agree at every row. -/
theorem mem_acceptedRows_iff (f : Term X) (y : Row X f.support) :
    y ∈ f.acceptedRows ↔ f.test y = true := by
  simp only [acceptedRows, mem_filter, mem_univ, true_and]

variable [∀ i, DecidableEq (X i)]

/-- Read a primitive relation supplied directly as a finite table. -/
def fromTable (S : Finset I) (rows : Finset (Row X S)) : Term X :=
  relation S (fun y => decide (y ∈ rows))

/-- Evaluating the test of a supplied table recovers all its rows and no others. -/
theorem acceptedRows_fromTable (S : Finset I) (rows : Finset (Row X S)) :
    (fromTable S rows).acceptedRows = rows := by
  ext y
  rw [mem_acceptedRows_iff]
  exact decide_eq_true_iff

end Term

variable [Fintype Q] (F : Q → Term X)

section Placement

variable [DecidableEq I] [DecidableEq Q] [Fintype T] (B : T → Finset I)

/-- Choose exactly one containing bag per term by finite enumeration of all placements. -/
def placements : Finset (Q → T) :=
  Fintype.piFinset fun q => univ.filter fun t => (F q).support ⊆ B t

/-- A placement belongs to the search precisely when every term is supported at its site. -/
theorem mem_placements_iff (site : Q → T) :
    site ∈ placements F B ↔ ∀ q, (F q).support ⊆ B (site q) := by
  simp only [placements, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]

/-- The support hypothesis of Theorem E.6 guarantees a nonempty finite placement search. -/
theorem placements_nonempty_iff :
    (placements F B).Nonempty ↔ ∀ q, ∃ t, (F q).support ⊆ B t := by
  constructor
  · rintro ⟨site, hsite⟩ q
    exact ⟨_, (mem_placements_iff F B _).mp hsite q⟩
  · intro h
    obtain ⟨site, hs⟩ := Classical.skolem.mp h
    exact ⟨site, (mem_placements_iff F B site).mpr hs⟩

end Placement

/-- The original rational objective, independent of any tree or placement. -/
def charge (x : ∀ i, X i) : ℚ≥0 :=
  ∑ q, (F q).fee (onSet x (F q).support)

/-- The global objective evaluates each term on the projection to its own support. -/
theorem charge_eq_sum (x : ∀ i, X i) :
    charge F x = ∑ q, (F q).fee (onSet x (F q).support) := rfl

section LocalFees

variable [DecidableEq T] (B : T → Finset I) (site : Q → T)
  (hs : ∀ q, (F q).support ⊆ B (site q))

/-- Contribution to one bag from the terms assigned there, with a failed test giving infinity. -/
def bagFee (t : T) (y : Row X (B t)) : Value :=
  ∑ q, if h : site q = t then
    (F q).weight (restrict (show (F q).support ⊆ B t from h ▸ hs q) y)
  else 0

/-- A bag accepts a row exactly when every relation assigned to that bag succeeds. -/
theorem bagFee_ne_top_iff (t : T) (y : Row X (B t)) :
    bagFee F B site hs t y ≠ ⊤ ↔ ∀ q, ∀ h : site q = t,
      (F q).test (restrict (show (F q).support ⊆ B t from h ▸ hs q) y) = true := by
  rw [bagFee, WithTop.sum_ne_top]
  constructor
  · intro h q hq
    specialize h q (mem_univ _)
    rw [dif_pos hq, Term.weight] at h
    by_contra hn
    exact h (if_neg hn)
  · intro h q _
    by_cases hq : site q = t
    · rw [dif_pos hq, Term.weight, if_pos (h q hq)]
      exact WithTop.coe_ne_top
    · rw [dif_neg hq]
      exact WithTop.coe_ne_top

/-- Theorem E.6, the explicit local cost at a bag. The sum charges exactly the assigned
terms and any failed relation makes the whole entry infinite. -/
theorem bagFee_eq_local (t : T) (y : Row X (B t)) :
    bagFee F B site hs t y =
      if ∀ q, ∀ h : site q = t,
          (F q).test (restrict (show (F q).support ⊆ B t from h ▸ hs q) y) = true then
        ↑(∑ q, if h : site q = t then
          (F q).fee (restrict (show (F q).support ⊆ B t from h ▸ hs q) y) else 0)
      else ⊤ := by
  split
  · rename_i h
    rw [bagFee, WithTop.coe_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : site q = t
    · rw [dif_pos hq, dif_pos hq, Term.weight, if_pos (h q hq)]
    · simp only [dif_neg hq, WithTop.coe_zero]
  · rename_i h
    by_contra hn
    exact h ((bagFee_ne_top_iff F B site hs t y).mp hn)

variable [Fintype T]

/-- Summing over all bags counts each original term exactly once, even at infinity. -/
theorem sum_bagFee (x : ∀ i, X i) :
    (∑ t, bagFee F B site hs t (family B x t)) =
      ∑ q, (F q).weight (onSet x (F q).support) := by
  unfold bagFee
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single (site q)]
  · rw [dif_pos rfl]
    rfl
  · intro t _ hne
    rw [dif_neg hne.symm]
  · simp

/-- The sum of local entries has the specified finite value exactly on legal assignments. -/
theorem sum_bagFee_eq (x : ∀ i, X i) :
    (∑ t, bagFee F B site hs t (family B x t)) =
      if ∀ q, (F q).test (onSet x (F q).support) = true then ↑(charge F x) else ⊤ := by
  rw [sum_bagFee]
  split
  · rename_i h
    rw [charge, WithTop.coe_sum]
    exact sum_congr rfl fun q _ => if_pos (h q)
  · rename_i h
    obtain ⟨q, hq⟩ := not_forall.mp h
    exact WithTop.sum_eq_top.mpr ⟨q, mem_univ _, if_neg hq⟩

end LocalFees

variable [DecidableEq I] [Fintype I] [∀ i, Fintype (X i)]

/-- Global specification set, defined directly by the original constraints. -/
def admissible : Finset (∀ i, X i) :=
  univ.filter fun x => ∀ q, (F q).test (onSet x (F q).support) = true

/-- Every relation is tested on its own projection of the assigned values. -/
theorem mem_admissible_iff (x : ∀ i, X i) :
    x ∈ admissible F ↔ ∀ q, (F q).test (onSet x (F q).support) = true := by
  simp only [admissible, mem_filter, mem_univ, true_and]

variable [∀ i, DecidableEq (X i)]
    [Fintype T] [DecidableEq T] {G : SimpleGraph T} [DecidableRel G.Adj]
    (hG : G.IsTree) (r : T) (B : T → Finset I)
    (hr : ∀ i, (G.induce {t | i ∈ B t}).Connected)
    (site : Q → T) (hs : ∀ q, (F q).support ⊆ B (site q))

/-- Theorem E.6. Compute the minimum and reconstruct all assignments to the original variables. -/
def optimize : Value × Finset (∀ i, X i) :=
  recover hG r hr (bagFee F B site hs)

/-- An optimized assignment corresponds to the selected family of rows for this placement. -/
theorem mem_optimize_iff_rows (x : ∀ i, X i) :
    x ∈ (optimize F hG r B hr site hs).2 ↔ family B x ∈
      ((bagProblem (orient hG r) B (bagFee F B site hs)).solve (emptyInput X (orient hG r) B)).2 :=
  mem_recover_iff_rows hG r hr (bagFee F B site hs) x

/-- An assignment is returned exactly when all original tests succeed and its total cost
equals the computed optimum. -/
theorem mem_optimize_iff (x : ∀ i, X i) :
    x ∈ (optimize F hG r B hr site hs).2 ↔ x ∈ admissible F ∧
      (charge F x : Value) = (optimize F hG r B hr site hs).1 := by
  unfold optimize
  rw [mem_recover_iff, sum_bagFee_eq, mem_admissible_iff]
  split <;> simp [*]

/-- The output is nonempty precisely at finite values. -/
theorem optimize_nonempty_iff :
    (optimize F hG r B hr site hs).2.Nonempty ↔ (optimize F hG r B hr site hs).1 ≠ ⊤ :=
  recover_nonempty_iff hG r hr (bagFee F B site hs)

/-- Theorem E.6. Local min-plus gives the exact global minimum, including the empty case. -/
theorem optimize_value :
    (optimize F hG r B hr site hs).1 =
      (admissible F).inf fun x => (charge F x : Value) := by
  apply le_antisymm
  · refine Finset.le_inf fun x hx => ?_
    have h := recover_le hG r hr (bagFee F B site hs) x
    rw [sum_bagFee_eq, if_pos ((mem_admissible_iff F x).mp hx)] at h
    exact h
  · by_cases h : (optimize F hG r B hr site hs).1 = ⊤
    · rw [h]
      exact le_top
    obtain ⟨x, hx⟩ := (optimize_nonempty_iff F hG r B hr site hs).mpr h
    obtain ⟨ha, he⟩ := (mem_optimize_iff F hG r B hr site hs x).mp hx
    exact Finset.inf_le_of_le ha he.le

/-- Theorem E.6 rejects an empty assignment family exactly by returning infinity. -/
theorem optimize_eq_top_iff :
    (optimize F hG r B hr site hs).1 = ⊤ ↔ admissible F = ∅ := by
  rw [optimize_value, Finset.inf_eq_top_iff, eq_empty_iff_forall_notMem]
  simp

/-- Global optimality criterion without reference to the local dynamic program's value. -/
theorem mem_optimize_iff_minimal (x : ∀ i, X i) :
    x ∈ (optimize F hG r B hr site hs).2 ↔
      x ∈ admissible F ∧ ∀ y ∈ admissible F, charge F x ≤ charge F y := by
  rw [mem_optimize_iff, optimize_value]
  refine and_congr_right fun hx => ?_
  have hle : (admissible F).inf (fun y => (charge F y : Value)) ≤ ↑(charge F x) :=
    Finset.inf_le hx
  rw [le_antisymm_iff, and_iff_left hle, Finset.le_inf_iff]
  simp only [WithTop.coe_le_coe]

/-- Choosing any other containing bag for each term recovers the identical optimum and
all the same named assignments. -/
theorem optimize_independent (site' : Q → T) (hs' : ∀ q, (F q).support ⊆ B (site' q)) :
    optimize F hG r B hr site hs = optimize F hG r B hr site' hs' := by
  apply Prod.ext
  · rw [optimize_value, optimize_value]
  · ext x
    rw [mem_optimize_iff_minimal, mem_optimize_iff_minimal]

section OneBag

omit [DecidableEq I] in
/-- The single bag containing all variables satisfies running intersection. -/
theorem oneBag_connected (i : I) :
    ((⊥ : SimpleGraph Unit).induce {t | i ∈ (fun _ : Unit => (univ : Finset I)) t}).Connected where
  preconnected := Preconnected.of_subsingleton
  nonempty := ⟨⟨(), mem_univ i⟩⟩

/-- The always available one-bag decomposition, also applicable to comparison equations. -/
def oneBag : Value × Finset (∀ i, X i) :=
  optimize F (G := ⊥) IsTree.of_subsingleton () (fun _ => univ)
    oneBag_connected (fun _ => ()) (fun _ => subset_univ _)

/-- A single bag computes the same objective as any tree decomposition. -/
theorem oneBag_value :
    (oneBag F).1 = (admissible F).inf fun x => (charge F x : Value) :=
  optimize_value F (G := ⊥) IsTree.of_subsingleton () (fun _ => univ)
    oneBag_connected (fun _ => ()) (fun _ => subset_univ _)

/-- Even with one bag every distinct optimal assignment is returned. -/
theorem mem_oneBag_iff (x : ∀ i, X i) :
    x ∈ (oneBag F).2 ↔ x ∈ admissible F ∧ ∀ y ∈ admissible F, charge F x ≤ charge F y :=
  mem_optimize_iff_minimal F (G := ⊥) IsTree.of_subsingleton () (fun _ => univ)
    oneBag_connected (fun _ => ()) (fun _ => subset_univ _) x

/-- For a single bag, membership can also be tested using the computed minimum. -/
theorem mem_oneBag_iff_value (x : ∀ i, X i) :
    x ∈ (oneBag F).2 ↔ x ∈ admissible F ∧ (charge F x : Value) = (oneBag F).1 :=
  mem_optimize_iff F (G := ⊥) IsTree.of_subsingleton () (fun _ => univ)
    oneBag_connected (fun _ => ()) (fun _ => subset_univ _) x

/-- The single bag has a minimizing row exactly at finite values. -/
theorem oneBag_nonempty_iff : (oneBag F).2.Nonempty ↔ (oneBag F).1 ≠ ⊤ :=
  optimize_nonempty_iff F (G := ⊥) IsTree.of_subsingleton () (fun _ => univ)
    oneBag_connected (fun _ => ()) (fun _ => subset_univ _)

/-- Every tree with a valid placement has the same complete output as the one-bag fallback. -/
theorem optimize_eq_oneBag : optimize F hG r B hr site hs = oneBag F := by
  apply Prod.ext
  · rw [optimize_value, oneBag_value]
  · ext x
    rw [mem_optimize_iff_minimal, mem_oneBag_iff]

/-- At zero fees the optimizer enumerates all solutions of the finite relations. -/
theorem oneBag_zero (h : ∀ q y, (F q).fee y = 0) : (oneBag F).2 = admissible F := by
  ext x
  rw [mem_oneBag_iff]
  simp [charge, h]

/-- A simultaneous test on a finite family of primitive variables can be placed in one bag. -/
def allSolutions (p : (∀ i, X i) → Bool) : Finset (∀ i, X i) :=
  (oneBag (X := X) (fun _ : Unit => Term.relation univ
    (fun y => p (fun i => y ⟨i, mem_univ i⟩)))).2

/-- A zero-cost bag enumerates precisely the candidates satisfying the given test. -/
theorem mem_allSolutions_iff (p : (∀ i, X i) → Bool) (x : ∀ i, X i) :
    x ∈ allSolutions p ↔ p x = true := by
  unfold allSolutions
  rw [oneBag_zero _ (by intros; rfl), mem_admissible_iff]
  exact ⟨fun h => h (), fun h _ => h⟩

end OneBag

section Examples

/-- Reject the all-true pair. The first bit raises the price and the second can tie. -/
def twoBitTerm (_ : Unit) : Term (fun _ : Unit => Bool × Bool) where
  support := univ
  test y := !(y ⟨(), mem_univ _⟩).1 || !(y ⟨(), mem_univ _⟩).2
  fee y := if (y ⟨(), mem_univ _⟩).1 then 2 else 1

/-- Exactly the two cheapest assignments survive, with one legal costlier assignment
and one illegal assignment both discarded. -/
theorem twoBit_minimizers (x : Unit → Bool × Bool) :
    x ∈ (oneBag twoBitTerm).2 ↔ (x ()).1 = false := by
  have fee (y : Unit → Bool × Bool) :
      charge twoBitTerm y = if (y ()).1 then 2 else 1 := by
    simp [charge, twoBitTerm, onSet_apply]
  rw [mem_oneBag_iff]
  constructor
  · intro h
    have hle := h.2 (fun _ => (false, false)) ((mem_admissible_iff _ _).mpr (by
      intro q
      rfl))
    rw [fee, fee] at hle
    cases he : (x ()).1 with
    | false => rfl
    | true =>
      rw [he, if_pos rfl, if_neg Bool.false_ne_true] at hle
      exact (one_lt_two.not_ge hle).elim
  · intro hx
    constructor
    · rw [mem_admissible_iff]
      simp [twoBitTerm, onSet_apply, hx]
    · intro y _
      rw [fee, fee, hx, if_neg Bool.false_ne_true]
      split
      · exact one_le_two
      · exact le_rfl

/-- A contradictory relation of empty support gives infinity and no assignments. -/
theorem impossible_relation :
    oneBag (X := fun _ : Unit => Bool)
      (fun _ : Unit => Term.relation ∅ (fun _ => false)) = (⊤, ∅) := by
  let F : Unit → Term (fun _ : Unit => Bool) := fun _ => Term.relation ∅ (fun _ => false)
  have h : admissible F = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun x hx => Bool.false_ne_true ((mem_admissible_iff F x).mp hx ())
  apply Prod.ext
  · change (oneBag F).1 = ⊤
    rw [oneBag_value, h, inf_empty]
  · exact (oneBag_zero F (fun _ _ => rfl)).trans h

end Examples

end SHIGURE.TreeOptimization
