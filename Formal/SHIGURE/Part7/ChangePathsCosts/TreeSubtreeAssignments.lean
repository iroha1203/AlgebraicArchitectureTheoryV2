import Formal.SHIGURE.Part7.ChangePathsCosts.TreeAssignments
import Formal.SHIGURE.Part7.ChangePathsCosts.TreeSubtree

/-! # Exact assignment semantics of the subtree tables in Theorem E.6

## Implementation notes

At each query the domain of a partial assignment is the union of the descendant bags.
No extension to exterior variables is required, even when the exterior has empty value types.
To compare two occurrences inside the subtree, we follow a walk in the original connected
occurrence graph. Any excursion outside the subtree crosses its incoming edge. Its common
variable therefore has a value at the subtree root, which we use along that excursion.
-/

namespace SHIGURE.TreeOptimization

open Finset SimpleGraph

universe u v w
variable {T : Type u} [Fintype T] [DecidableEq T] {G : SimpleGraph T}
    [DecidableRel G.Adj] (hG : G.IsTree) (r t : T)

section Links

variable {Y : T → Type v} {Z : T → Type w} (A : Problem (orient hG r) Y Z)

/-- The retained parent equations use exactly the original child restrictions.
This form removes the transport along the equality of the two parent pointers. -/
theorem subtree_linked_iff (σ : Z t) (y : ∀ u : descendants hG r t, Y u.val) :
    (subtreeProblem hG r t A).Linked σ y ↔
      A.read t (y (subtreeRoot hG r t)) = σ ∧
      ∀ u : descendants hG r t, ∀ hu : u ≠ subtreeRoot hG r t,
      A.read u.val (y u) = A.send u.val (parent_mem_descendants hG r t hu).1
        (y ⟨(orient hG r).parent u.val, (parent_mem_descendants hG r t hu).2⟩) := by
  have carry (v : descendants hG r t) {a : T} (he : v.val = a) (ha : a ∈ descendants hG r t) :
      (he ▸ y v : Y a) = y ⟨a, ha⟩ := by subst a; rfl
  refine and_congr_right fun _ => forall_congr' fun u => forall_congr' fun hu => ?_
  change (A.read u.val (y u) = A.send u.val _
    ((subtree_parent hG r t hu) ▸ y ((subtreeLayout hG r t).parent u))) ↔ _
  rw [carry _ _ (parent_mem_descendants hG r t hu).2]

end Links

variable {I : Type v} [DecidableEq I] {X : I → Type w} (B : T → Finset I)

/-- The domain on which a subtree query must return values. -/
def subtreeScope : Finset I := (descendants hG r t).biUnion B

/-- Every descendant bag is contained in the subtree's domain. -/
theorem bag_subset_scope (u : descendants hG r t) : B u.val ⊆ subtreeScope hG r t B :=
  fun _ hi => mem_biUnion.mpr ⟨u.val, u.property, hi⟩

/-- Restrict a partial assignment to all and only the descendant bags. -/
def subtreeRows (x : Row X (subtreeScope hG r t B)) (u : descendants hG r t) :
    Row X (B u.val) :=
  restrict (bag_subset_scope hG r t B u) x

/-- Read the specified input from a partial assignment. -/
def incoming (x : Row X (subtreeScope hG r t B)) :
    Row X (separator (orient hG r) B t) :=
  restrict ((separator_subset _ _ _).trans
    (bag_subset_scope hG r t B (subtreeRoot hG r t))) x

/-- The union of the bags has no extra coordinates, so all its values are detected. -/
theorem subtreeRows_injective :
    Function.Injective (subtreeRows (X := X) hG r t B) := by
  intro x x' he
  funext i
  obtain ⟨a, ha, hi⟩ := mem_biUnion.mp i.property
  exact congrFun (congrFun he ⟨a, ha⟩) ⟨i.val, hi⟩

variable (fees : ∀ u, Row X (B u) → Value)

/-- Use the original parent intersections while restricting a bag problem to a subtree. -/
abbrev subtreeBags := subtreeProblem hG r t (bagProblem (orient hG r) B fees)

/-- Reading a partial assignment satisfies every internal equation and its external input. -/
theorem subtreeRows_linked (x : Row X (subtreeScope hG r t B)) :
    (subtreeBags hG r t B fees).Linked (incoming hG r t B x) (subtreeRows hG r t B x) := by
  rw [subtree_linked_iff]
  exact ⟨rfl, fun _ _ => rfl⟩

variable {B fees}
    {σ : Row X (separator (orient hG r) B t)}
    {y : ∀ u : descendants hG r t, Row X (B u.val)}

/-- Internal edges enforce equality of each common coordinate. -/
theorem subtree_agree_adjacent (hy : (subtreeBags hG r t B fees).Linked σ y)
    {a b : descendants hG r t} (hab : G.Adj a.val b.val)
    {i : I} (ha : i ∈ B a.val) (hb : i ∈ B b.val) :
    y a ⟨i, ha⟩ = y b ⟨i, hb⟩ := by
  have parent {u v : descendants hG r t} (hne : u.val ≠ r)
      (he : (orient hG r).parent u.val = v.val)
      (hi : i ∈ B u.val) (hj : i ∈ B v.val) : y u ⟨i, hi⟩ = y v ⟨i, hj⟩ := by
    have hn : u ≠ subtreeRoot hG r t := by
      rintro rfl
      exact parent_notMem_descendants hG r t hne (he.symm ▸ v.property)
    have hs : i ∈ separator (orient hG r) B u.val := by
      rw [separator_of_ne_root (orient hG r) B hne, he]
      exact mem_inter.mpr ⟨hi, hj⟩
    have hv : (⟨(orient hG r).parent u.val, (parent_mem_descendants hG r t hn).2⟩ :
        descendants hG r t) = v := Subtype.ext he
    have h := ((subtree_linked_iff hG r t _ _ _).mp hy).2 u hn
    have hv' : ∀ v' : descendants hG r t, v' = v → ∀ h' : i ∈ B v'.val,
        y v' ⟨i, h'⟩ = y v ⟨i, hj⟩ := by
      rintro _ rfl _
      rfl
    exact (congrFun h ⟨i, hs⟩).trans (hv' _ hv _)
  rcases (adj_iff_orient_parent hG r).mp hab with ⟨hn, he⟩ | ⟨hn, he⟩
  · exact parent hn he ha hb
  · exact (parent hn he hb ha).symm

/-- Running intersection suffices on the subtree itself. At every excursion outside
the subtree the shared variable is read at the same incoming edge. -/
theorem subtree_agree_occurrences (hy : (subtreeBags hG r t B fees).Linked σ y)
    {i : I} (hc : (G.induce {u | i ∈ B u}).Connected)
    {a b : descendants hG r t} (ha : i ∈ B a.val) (hb : i ∈ B b.val) :
    y a ⟨i, ha⟩ = y b ⟨i, hb⟩ := by
  let val (u : {v : T // i ∈ B v}) : X i :=
    if h : u.val ∈ descendants hG r t then y ⟨u.val, h⟩ ⟨i, u.property⟩
    else y (subtreeRoot hG r t)
      ⟨i, (shared_with_outside hG r t hc a.property h ha u.property).2.1⟩
  have exit {u v : {z : T // i ∈ B z}} (hu : u.val ∈ descendants hG r t)
      (hv : v.val ∉ descendants hG r t) (h : G.Adj u.val v.val) : val u = val v := by
    have he : (⟨u.val, hu⟩ : descendants hG r t) = subtreeRoot hG r t :=
      Subtype.ext (crossing_edge hG r t hu hv h).1
    have aux (w : descendants hG r t) (hw : w = subtreeRoot hG r t)
        (hi : i ∈ B w.val) (hj : i ∈ B t) :
        y w ⟨i, hi⟩ = y (subtreeRoot hG r t) ⟨i, hj⟩ := by subst w; rfl
    simp only [val, dif_pos hu, dif_neg hv]
    exact aux _ he _ _
  have step {u v : {z : T // i ∈ B z}} (h : G.Adj u.val v.val) : val u = val v := by
    by_cases hu : u.val ∈ descendants hG r t
    · by_cases hv : v.val ∈ descendants hG r t
      · simp only [val, dif_pos hu, dif_pos hv]
        exact subtree_agree_adjacent hG r t hy (a := ⟨u.val, hu⟩) (b := ⟨v.val, hv⟩)
          h u.property v.property
      · exact exit hu hv h
    · by_cases hv : v.val ∈ descendants hG r t
      · exact (exit hv hu h.symm).symm
      · simp only [val, dif_neg hu, dif_neg hv]
  have aux {u v : {z : T // i ∈ B z}} (p : (G.induce {z | i ∈ B z}).Walk u v) :
      val u = val v := by
    induction p with
    | nil => rfl
    | @cons u v w huv _ ih => exact (step (u := u) (v := v) huv).trans ih
  obtain ⟨p⟩ := hc ⟨a.val, ha⟩ ⟨b.val, hb⟩
  have he := aux p
  simp only [val, dif_pos a.property, dif_pos b.property] at he
  exact he

variable (hr : ∀ i, (G.induce {u | i ∈ B u}).Connected)
  [∀ i, Fintype (X i)]
include hr

/-- Each variable occurring in the subtree has a unique value across its occurrences. -/
theorem subtree_unique_value (hy : (subtreeBags hG r t B fees).Linked σ y)
    (i : subtreeScope hG r t B) :
    ∃! z : X i.val, z ∈ univ ∧ ∀ u : descendants hG r t,
      ∀ hi : i.val ∈ B u.val, z = y u ⟨i.val, hi⟩ := by
  obtain ⟨a, ha, hi⟩ := mem_biUnion.mp i.property
  refine ⟨y ⟨a, ha⟩ ⟨i.val, hi⟩, ⟨mem_univ _, ?_⟩, fun _ h => h.2 ⟨a, ha⟩ hi⟩
  exact fun u hu => subtree_agree_occurrences hG r t hy (hr i.val)
    (a := ⟨a, ha⟩) (b := u) hi hu

variable [∀ i, DecidableEq (X i)]

/-- Compute the partial assignment using only the values stored at descendant bags. -/
def subtreeGlue (hy : (subtreeBags hG r t B fees).Linked σ y) :
    Row X (subtreeScope hG r t B) :=
  fun i => (univ : Finset (X i.val)).choose
    (fun z => ∀ u : descendants hG r t, ∀ hi : i.val ∈ B u.val, z = y u ⟨i.val, hi⟩)
    (subtree_unique_value hG r t hr hy i)

/-- Reading the computed partial assignment recovers the exact family on the subtree. -/
theorem subtreeRows_glue (hy : (subtreeBags hG r t B fees).Linked σ y) :
    subtreeRows hG r t B (subtreeGlue hG r t hr hy) = y := by
  funext u i
  exact choose_property _ _ (subtree_unique_value hG r t hr hy
    ⟨i.val, bag_subset_scope hG r t B u i.property⟩) u i.property

/-- Gluing recovers precisely the requested separator input. -/
theorem incoming_glue (hy : (subtreeBags hG r t B fees).Linked σ y) :
    incoming hG r t B (subtreeGlue hG r t hr hy) = σ := by
  have he := congrFun (subtreeRows_glue hG r t hr hy) (subtreeRoot hG r t)
  exact (congrArg ((bagProblem (orient hG r) B fees).read t) he).trans hy.1

/-- The separator equations on the subtree are necessary and sufficient for a unique
partial assignment whose domain is the union of its bags and whose input is σ. -/
theorem subtree_linked_iff_unique :
    (subtreeBags hG r t B fees).Linked σ y ↔
      ∃! x : Row X (subtreeScope hG r t B), incoming hG r t B x = σ ∧
        subtreeRows hG r t B x = y := by
  constructor
  · intro hy
    refine ⟨subtreeGlue hG r t hr hy,
      ⟨incoming_glue hG r t hr hy, subtreeRows_glue hG r t hr hy⟩, ?_⟩
    exact fun x hx => subtreeRows_injective hG r t B (hx.2.trans (subtreeRows_glue hG r t hr hy).symm)
  · rintro ⟨x, ⟨hx, rfl⟩, _⟩
    rw [← hx]
    exact subtreeRows_linked hG r t B fees x

variable (fees σ)

/-- Total cost over the variables in the union, charging each descendant once. -/
def subtreeCost (x : Row X (subtreeScope hG r t B)) : Value :=
  ∑ u : descendants hG r t, fees u.val (subtreeRows hG r t B x u)

/-- Theorem E.6 at a specified separator. The value minimizes the cost over precisely
those assignments to the subtree variables whose restriction is the query. -/
theorem subtree_minimum :
    (bagProblem (orient hG r) B fees).entry t σ =
      (univ.filter fun x : Row X (subtreeScope hG r t B) =>
        incoming hG r t B x = σ).inf (subtreeCost hG r t fees) := by
  let S := subtreeBags hG r t B fees
  rw [(subtree_spec hG r t (bagProblem (orient hG r) B fees) σ).1]
  apply le_antisymm
  · refine Finset.le_inf fun x hx => ?_
    have hy : S.Linked σ (subtreeRows hG r t B x) := by
      rw [← (mem_filter.mp hx).2]
      exact subtreeRows_linked hG r t B fees x
    exact Finset.inf_le (mem_filter.mpr ⟨mem_univ _, hy⟩)
  · refine Finset.le_inf fun y hy => ?_
    obtain ⟨x, ⟨hx, rfl⟩, _⟩ :=
      (subtree_linked_iff_unique hG r t hr).mp (mem_filter.mp hy).2
    exact Finset.inf_le (mem_filter.mpr ⟨mem_univ _, hx⟩)

/-- Glue all stored combinations for the chosen query without filling exterior variables. -/
def subtreeWinners : Finset (Row X (subtreeScope hG r t B)) :=
  let S := subtreeBags hG r t B fees
  (S.assemble σ).attach.image fun y =>
    subtreeGlue hG r t hr (S.mem_assemble_iff.mp y.property).2

/-- Every finite tied optimizer on the subtree variables is recovered, and only these. -/
theorem mem_subtreeWinners_iff (x : Row X (subtreeScope hG r t B)) :
    x ∈ subtreeWinners hG r t fees σ hr ↔
      incoming hG r t B x = σ ∧ subtreeCost hG r t fees x ≠ ⊤ ∧
      subtreeCost hG r t fees x = (bagProblem (orient hG r) B fees).entry t σ := by
  let S := subtreeBags hG r t B fees
  have spec := (subtree_spec hG r t (bagProblem (orient hG r) B fees) σ).2.1
  unfold subtreeWinners
  change _ ↔ _ ∧ S.total (subtreeRows hG r t B x) ≠ ⊤ ∧
    S.total (subtreeRows hG r t B x) = _
  constructor
  · intro hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    refine ⟨incoming_glue hG r t hr _, ?_⟩
    rw [subtreeRows_glue]
    exact ((spec y.val).mp y.property).2
  · rintro ⟨hx, hf, he⟩
    have hl : S.Linked σ (subtreeRows hG r t B x) := by
      rw [← hx]
      exact subtreeRows_linked hG r t B fees x
    have hy := (spec _).mpr ⟨hl, hf, he⟩
    refine mem_image.mpr ⟨⟨subtreeRows hG r t B x, hy⟩, mem_attach _ _, ?_⟩
    exact subtreeRows_injective hG r t B (subtreeRows_glue hG r t hr hl)

/-- An infinite table entry is equivalent to the absence of a legal partial assignment
with exactly the prescribed values on the shared coordinates. -/
theorem subtree_eq_top_iff :
    (bagProblem (orient hG r) B fees).entry t σ = ⊤ ↔
      ¬ ∃ x, incoming hG r t B x = σ ∧ subtreeCost hG r t fees x ≠ ⊤ := by
  rw [subtree_minimum (hr := hr), Finset.inf_eq_top_iff]
  simp

/-- There is at least one reconstructed partial assignment at every finite table entry. -/
theorem subtreeWinners_nonempty_iff :
    (subtreeWinners hG r t fees σ hr).Nonempty ↔
      (bagProblem (orient hG r) B fees).entry t σ ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨_, hf, he⟩ := (mem_subtreeWinners_iff (hr := hr) hG r t fees σ x).mp hx
    exact he ▸ hf
  · intro h
    obtain ⟨y, hy⟩ := ((subtree_spec hG r t (bagProblem (orient hG r) B fees) σ).2.2).mpr h
    unfold subtreeWinners
    exact ⟨_, mem_image.mpr ⟨⟨y, hy⟩, mem_attach _ _, rfl⟩⟩

variable [Fintype I]

/-- Theorem E.6. Each reconstructed global minimizer restricts to a reconstructed
partial minimizer for every query that it induces on the tree. -/
theorem restrict_recovered {x : ∀ i, X i} (hx : x ∈ (recover hG r hr fees).2) :
    onSet x (subtreeScope hG r t B) ∈
      subtreeWinners hG r t fees (onSet x (separator (orient hG r) B t)) hr := by
  let A := bagProblem (orient hG r) B fees
  let s := onSet x (separator (orient hG r) B t)
  have h := (mem_recover_iff_rows hG r hr fees x).mp hx
  rw [A.solve_eq (orient_ordered hG r)] at h
  have hs := subtree_assembled hG r t A h
  refine (mem_subtreeWinners_iff (hr := hr) hG r t fees s _).mpr ⟨rfl, ?_⟩
  exact (((subtree_spec hG r t A s).2.1 _).mp hs).2

end SHIGURE.TreeOptimization
