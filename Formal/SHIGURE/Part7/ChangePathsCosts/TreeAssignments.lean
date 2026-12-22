import Formal.SHIGURE.Part7.ChangePathsCosts.TreeLayout
import Formal.SHIGURE.Part7.ChangePathsCosts.TreeOptimality

/-! # Gluing the finite bag assignments in Theorem E.6

## Implementation notes

The coordinate type `X i` may depend on the variable i, including empty types. A local row
is a dependent function on the exact bag. It never needs a default outside the bag.
The induced graph on the occurrences of each variable is connected, hence nonempty.
Agreement on the oriented separators propagates along a walk in this induced graph.
We compute the unique common value by finite search and prove both inverse identities.
-/

namespace SHIGURE.TreeOptimization

open Finset SimpleGraph

universe u v w

variable {T : Type u} {I : Type v} (X : I → Type w)

/-- A row assigns a value of the appropriate type to each variable in its support. -/
abbrev Row (S : Finset I) := ∀ i : S, X i.val

variable {X}

/-- Restrict a row to a smaller support without changing any value. -/
def restrict {S B : Finset I} (h : S ⊆ B) (x : Row X B) : Row X S :=
  fun i => x ⟨i.1, h i.2⟩

/-- Read a global assignment on a finite support. -/
def onSet (x : ∀ i, X i) (S : Finset I) : Row X S := fun i => x i.1

/-- Reading one coordinate of a restricted assignment gives its original value. -/
theorem onSet_apply (x : ∀ i, X i) (S : Finset I) (i : S) : onSet x S i = x i.val := rfl

/-- The local rows of a global assignment on a specified family of bags. -/
def family (B : T → Finset I) (x : ∀ i, X i) (t : T) : Row X (B t) := onSet x (B t)

variable [DecidableEq T] [DecidableEq I]

/-- Theorem E.6 uses the parent intersection at each non-root bag and the empty root input. -/
def separator (P : Layout T) (B : T → Finset I) (t : T) : Finset I :=
  if t = P.root then ∅ else B t ∩ B (P.parent t)

/-- At a non-root node the shared coordinates are exactly the intersection with its parent. -/
theorem separator_of_ne_root (P : Layout T) (B : T → Finset I) {t : T} (h : t ≠ P.root) :
    separator P B t = B t ∩ B (P.parent t) := if_neg h

/-- The separator is contained in its current bag. -/
theorem separator_subset (P : Layout T) (B : T → Finset I) (t : T) :
    separator P B t ⊆ B t := by
  by_cases h : t = P.root
  · simp [separator, h]
  · rw [separator_of_ne_root P B h]
    exact inter_subset_left

/-- The separator is also contained in the parent bag at every child edge. -/
theorem separator_subset_parent (P : Layout T) (B : T → Finset I) (t : T)
    (ht : t ≠ P.root) : separator P B t ⊆ B (P.parent t) := by
  rw [separator_of_ne_root P B ht]
  exact inter_subset_right

/-- There is one empty row at the root even when a value type is empty. -/
def emptyInput (X : I → Type w) (P : Layout T) (B : T → Finset I) :
    Row X (separator P B P.root) :=
  fun i => False.elim (by simpa [separator] using i.property)

/-- Instantiate the two restrictions of the min-plus computation with the actual bags. -/
def bagProblem (P : Layout T) (B : T → Finset I) (fees : ∀ t, Row X (B t) → Value) :
    Problem P (fun t => Row X (B t)) (fun t => Row X (separator P B t)) where
  read t := restrict (separator_subset P B t)
  send u hu := restrict (separator_subset_parent P B u hu)
  fee := fees

section Gluing

variable {B : T → Finset I} {fees : ∀ t, Row X (B t) → Value}

/-- A global assignment restricts to rows agreeing on every separator. -/
theorem family_linked (P : Layout T) (x : ∀ i, X i) :
    (bagProblem P B fees).Linked (emptyInput X P B) (family B x) := by
  constructor
  · funext i
    exact False.elim (by simpa [separator] using i.property)
  · intro u hu
    rfl

variable [Fintype T] {G : SimpleGraph T} [DecidableRel G.Adj]
  (hG : G.IsTree) (r : T) {y : ∀ t, Row X (B t)}

/-- The local link equations imply equality at every common variable of two adjacent bags. -/
theorem agree_adjacent (hy : (bagProblem (orient hG r) B fees).Linked
    (emptyInput X (orient hG r) B) y) {t u : T} (htu : G.Adj t u)
    {i : I} (ht : i ∈ B t) (hu : i ∈ B u) : y t ⟨i, ht⟩ = y u ⟨i, hu⟩ := by
  have parent (a : T) (ha : a ≠ r) (hi : i ∈ B a)
      (hj : i ∈ B ((orient hG r).parent a)) :
      y a ⟨i, hi⟩ = y ((orient hG r).parent a) ⟨i, hj⟩ := by
    have hsep : i ∈ separator (orient hG r) B a := by
      rw [separator_of_ne_root (orient hG r) B ha]
      exact mem_inter.mpr ⟨hi, hj⟩
    exact congrFun (hy.2 a ha) ⟨i, hsep⟩
  rcases (adj_iff_orient_parent hG r).mp htu with ⟨hne, rfl⟩ | ⟨hne, rfl⟩
  · exact parent t hne ht hu
  · exact (parent u hne hu ht).symm

/-- Running intersection propagates a shared value along every path of bags containing it. -/
theorem agree_occurrences (hy : (bagProblem (orient hG r) B fees).Linked
    (emptyInput X (orient hG r) B) y) (i : I)
    (hc : (G.induce {t | i ∈ B t}).Connected)
    {t u : T} (ht : i ∈ B t) (hu : i ∈ B u) : y t ⟨i, ht⟩ = y u ⟨i, hu⟩ := by
  let val : {a : T // i ∈ B a} → X i := fun a => y a.1 ⟨i, a.2⟩
  have aux {a b : {a : T // i ∈ B a}} (p : (G.induce {t | i ∈ B t}).Walk a b) :
      val a = val b := by
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      exact (agree_adjacent hG r hy (show G.Adj a.val b.val from hab)
        (i := i) a.property b.property).trans ih
  obtain ⟨p⟩ := hc ⟨t, ht⟩ ⟨u, hu⟩
  exact aux p

variable [∀ i, Fintype (X i)]
variable (hr : ∀ i, (G.induce {t | i ∈ B t}).Connected)
include hr

/-- All occurrences have a unique common value in the original finite domain. -/
theorem existsUnique_value (hy : (bagProblem (orient hG r) B fees).Linked
    (emptyInput X (orient hG r) B) y) (i : I) :
    ∃! z : X i, z ∈ univ ∧ ∀ t (ht : i ∈ B t), z = y t ⟨i, ht⟩ := by
  obtain ⟨⟨t, ht⟩⟩ := (hr i).nonempty
  exact ⟨y t ⟨i, ht⟩, ⟨mem_univ _,
    fun _ hu => agree_occurrences hG r hy i (hr i) ht hu⟩,
    fun _ hz => hz.2 t ht⟩

variable [∀ i, DecidableEq (X i)]

/-- Compute each global value from the finite occurrence data. -/
def glue (hy : (bagProblem (orient hG r) B fees).Linked
    (emptyInput X (orient hG r) B) y) : ∀ i, X i :=
  fun i => (univ : Finset (X i)).choose (fun z => ∀ t (ht : i ∈ B t), z = y t ⟨i, ht⟩)
    (existsUnique_value hG r hr hy i)

/-- Every originally stored row is recovered exactly, including all shared coordinates. -/
theorem family_glue (hy : (bagProblem (orient hG r) B fees).Linked
    (emptyInput X (orient hG r) B) y) : family B (glue hG r hr hy) = y := by
  funext t i
  exact choose_property _ _ (existsUnique_value hG r hr hy i.1) t i.2

/-- Reading and gluing is the identity on all assignments to the original variables. -/
theorem glue_family (fees : ∀ t, Row X (B t) → Value) (x : ∀ i, X i) :
    glue hG r hr (family_linked (B := B) (fees := fees) (orient hG r) x) = x := by
  funext i
  obtain ⟨⟨t, ht⟩⟩ := (hr i).nonempty
  exact congrFun (congrFun (family_glue hG r hr
    (family_linked (B := B) (fees := fees) (orient hG r) x)) t) ⟨i, ht⟩

/-- Theorem E.6, exact equivalence between assignments and separator-compatible local rows. -/
def familyEquiv (fees : ∀ t, Row X (B t) → Value) :
    (∀ i, X i) ≃ {y // (bagProblem (orient hG r) B fees).Linked
      (emptyInput X (orient hG r) B) y} where
  toFun x := ⟨family B x, family_linked _ _⟩
  invFun y := glue hG r hr y.property
  left_inv := glue_family hG r hr fees
  right_inv y := Subtype.ext (family_glue hG r hr y.property)

end Gluing

section Recovery

variable [Fintype T] {G : SimpleGraph T} [DecidableRel G.Adj]
    (hG : G.IsTree) (r : T) {B : T → Finset I}
    (hr : ∀ i, (G.induce {t | i ∈ B t}).Connected)
    [Fintype I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (fees : ∀ t, Row X (B t) → Value)

/-- Run the finite bag computation and glue only the combinations it returns. -/
def recover : Value × Finset (∀ i, X i) :=
  let A := bagProblem (orient hG r) B fees
  let σ := emptyInput X (orient hG r) B
  let out := A.solve σ
  (out.1, out.2.attach.image fun y =>
    glue hG r hr (((A.solve_spec (orient_ordered hG r) σ).2.1 y.val).mp y.property).1)

/-- Gluing and reading are inverse on the computed choices as well as on all linked rows. -/
theorem mem_recover_iff_rows (x : ∀ i, X i) :
    x ∈ (recover hG r hr fees).2 ↔ family B x ∈
      ((bagProblem (orient hG r) B fees).solve (emptyInput X (orient hG r) B)).2 := by
  unfold recover
  constructor
  · intro hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    rw [family_glue]
    exact y.property
  · intro hx
    refine mem_image.mpr ⟨⟨family B x, hx⟩, mem_attach _ _, ?_⟩
    exact glue_family hG r hr fees x

/-- The finite computation returns every global assignment minimizing the sum of bag fees. -/
theorem mem_recover_iff (x : ∀ i, X i) :
    x ∈ (recover hG r hr fees).2 ↔
      (∑ t, fees t (family B x t)) ≠ ⊤ ∧
      (∑ t, fees t (family B x t)) = (recover hG r hr fees).1 := by
  let A := bagProblem (orient hG r) B fees
  let σ := emptyInput X (orient hG r) B
  rw [mem_recover_iff_rows, (A.solve_spec (orient_ordered hG r) σ).2.1]
  exact and_iff_right (family_linked _ _)

/-- Every global assignment gives an upper bound on the optimum. -/
theorem recover_le (x : ∀ i, X i) :
    (recover hG r hr fees).1 ≤ ∑ t, fees t (family B x t) := by
  let A := bagProblem (orient hG r) B fees
  let σ := emptyInput X (orient hG r) B
  change (A.solve σ).1 ≤ A.total (family B x)
  rw [A.solve_eq (orient_ordered hG r)]
  exact A.entry_le_total (orient_ordered hG r) (family_linked _ _)

/-- A finite root value gives at least one reconstructed assignment, and conversely. -/
theorem recover_nonempty_iff :
    (recover hG r hr fees).2.Nonempty ↔ (recover hG r hr fees).1 ≠ ⊤ := by
  let A := bagProblem (orient hG r) B fees
  let σ := emptyInput X (orient hG r) B
  change _ ↔ (A.solve σ).1 ≠ ⊤
  rw [← (A.solve_spec (orient_ordered hG r) σ).2.2]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨family B x, (mem_recover_iff_rows hG r hr fees x).mp hx⟩
  · rintro ⟨y, hy⟩
    have hl := (((A.solve_spec (orient_ordered hG r) σ).2.1 y).mp hy).1
    refine ⟨glue hG r hr hl, (mem_recover_iff_rows hG r hr fees _).mpr ?_⟩
    rw [family_glue]
    exact hy

end Recovery

end SHIGURE.TreeOptimization
