import Formal.SHIGURE.Part1.Signature
import Formal.SHIGURE.Part6.ObservationRevision.InvalidationCone
import Mathlib.Tactic.Simps.Basic

/-! # Supports of primitive constraints in Setting 19.3

## Implementation notes

A coordinate has its own type. A reader decodes a single entry in that type,
so its locality follows from evaluation. A graph row uses one coordinate per
candidate output. Splitting uniqueness into pairs keeps its edges separate
from the whole row needed for existence. A domain bit is equivalent to
existence in the row, covering both implications of (1.1).

A shared slot has its own coordinate even when the family of occurrences is
empty. A reference collects the supports for every permitted target. Using
only the current target would make this support depend on the assignment.
All families are indexed by arbitrary types, so no enumeration is required.
-/

namespace SHIGURE.Observation.Revision

universe u v w t
variable {ι : Type u} {X : ι → Type v} {B : Type w} {Z : Type t}

/-- Locality API for Setting 19.3. Reading a family of primitive entries
requires only their coordinates, including when the family is empty. -/
theorem depends_readings (i : B → ι) (read : ∀ b, X (i b) → Z) :
    DependsOn (fun x => fun b => read b (x (i b))) (Set.range i) := by
  intro x y h
  exact funext fun b => congrArg (read b) (h (i b) (Set.mem_range_self b))

/-- Setting 19.3 for a value selecting a target with possibly many entries.
Each candidate computation uses its own support. Agreement on the union
preserves the selection and then the selected computation. -/
theorem depends_select (r : ι) (select : X r → B) (S : B → Set ι)
    (f : B → ((i : ι) → X i) → Z) (hf : ∀ b, DependsOn (f b) (S b)) :
    DependsOn (fun x => f (select (x r)) x) (insert r (⋃ b, S b)) := by
  intro x y h
  dsimp only
  rw [h r (Set.mem_insert _ _)]
  exact hf _ (x := x) (y := y) fun j hj => h j (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨_, hj⟩))

namespace Constraint

/-- Setting 19.3 joins the two graph entries used to test uniqueness
at a fixed input. The projections reduce to this edge and implication. -/
@[simps support test]
def graphUnique (i : B → ι) (read : ∀ b, X (i b) → Prop) (b c : B) : Constraint X where
  support := {i b, i c}
  test x := read b (x (i b)) → read c (x (i c)) → b = c

/-- The declared support suffices for the graphUnique test. -/
theorem graphUnique_local (i : B → ι) (read : ∀ b, X (i b) → Prop) (b c : B) :
    DependsOn (graphUnique i read b c).test (graphUnique i read b c).support := fun {x y} h => by
    simp only [graphUnique_test]
    rw [h (i b) (Or.inl rfl), h (i c) (Or.inr rfl)]

/-- Setting 19.3 joins all candidates at an input of a total operation
or quantity. The projections reduce to the row and its existence test. -/
@[simps support test]
def graphTotal (i : B → ι) (read : ∀ b, X (i b) → Prop) : Constraint X where
  support := Set.range i
  test x := ∃ b, read b (x (i b))

/-- The declared support suffices for the graphTotal test. -/
theorem graphTotal_local (i : B → ι) (read : ∀ b, X (i b) → Prop) :
    DependsOn (graphTotal i read).test (graphTotal i read).support :=
  fun {x y} h => congrArg Exists (depends_readings i read (x := x) (y := y) h)

/-- Setting 19.3 links the partial domain entry to the whole graph row.
The projections expose the enlarged support and the two-way test. -/
@[simps support test]
def graphDomain (i : B → ι) (read : ∀ b, X (i b) → Prop)
    (d : ι) (domain : X d → Prop) : Constraint X where
  support := insert d (Set.range i)
  test x := domain (x d) ↔ ∃ b, read b (x (i b))

/-- The declared support suffices for the graphDomain test. -/
theorem graphDomain_local (i : B → ι) (read : ∀ b, X (i b) → Prop)
    (d : ι) (domain : X d → Prop) :
    DependsOn (graphDomain i read d domain).test (graphDomain i read d domain).support :=
  fun {x y} h => congrArg₂ Iff (congrArg domain (h d (Set.mem_insert _ _)))
    (congrArg Exists (depends_readings i read (x := x) (y := y) fun j hj =>
      h j (Set.mem_insert_of_mem _ hj)))

section Graph

variable {A : Type t} (i : A → B → ι) (read : ∀ a b, X (i a b) → Prop) (x : ∀ j, X j)

/-- The pairwise tests in Setting 19.3 are jointly equivalent to the
functionality clause of (1.1) for the graph read from the product. -/
theorem rightUnique_iff :
    Relator.RightUnique (fun a b => read a b (x (i a b))) ↔
      ∀ a b c, (graphUnique (i a) (read a) b c).test x :=
  ⟨fun h _ _ _ hb hc => h hb hc, fun h {a b c} => h a b c⟩

/-- The supported total-operation tests of Setting 19.3 recover exactly
the Part 1 graph conditions, even for an empty output sort. -/
theorem isTotal_iff :
    GraphPresentation.IsTotal (fun a b => read a b (x (i a b))) ↔
      (∀ a b c, (graphUnique (i a) (read a) b c).test x) ∧
      ∀ a, (graphTotal (i a) (read a)).test x :=
  and_congr_left' (rightUnique_iff i read x)

/-- The partial-operation tests of Setting 19.3 force absence of every
output outside the domain and existence within it, exactly as in (1.1). -/
theorem isPartial_iff (d : A → ι) (domain : ∀ a, X (d a) → Prop) :
    GraphPresentation.IsPartial {a | domain a (x (d a))} (fun a b => read a b (x (i a b))) ↔
      (∀ a b c, (graphUnique (i a) (read a) b c).test x) ∧
      ∀ a, (graphDomain (i a) (read a) (d a) (domain a)).test x := by
  constructor
  · rintro ⟨hu, hc, he⟩
    refine ⟨(rightUnique_iff i read x).mp hu, fun a => ⟨he a, ?_⟩⟩
    rintro ⟨b, hb⟩
    exact hc a b hb
  · rintro ⟨hu, hd⟩
    exact ⟨(rightUnique_iff i read x).mpr hu, fun a b hb => (hd a).mpr ⟨b, hb⟩,
      fun a => (hd a).mp⟩

end Graph

/-- A named slot of Definition 18.1 links every occurrence in Setting 19.3.
The projections expose the joint support and equality at each occurrence. -/
@[simps support test]
def sharedSlot (s : ι) (i : B → ι) (read : ∀ b, X (i b) → X s) : Constraint X where
  support := insert s (Set.range i)
  test x := ∀ b, read b (x (i b)) = x s

/-- The declared support suffices for the sharedSlot test. -/
theorem sharedSlot_local (s : ι) (i : B → ι) (read : ∀ b, X (i b) → X s) :
    DependsOn (sharedSlot s i read).test (sharedSlot s i read).support := fun {x y} h => by
    apply propext
    apply forall_congr'
    intro b
    rw [h (i b) (Set.mem_insert_of_mem _ (Set.mem_range_self b)), h s (Set.mem_insert _ _)]

/-- The single-entry reference constraint of Setting 19.3. The projections
expose all allowed targets in the support and the selected test at evaluation. -/
@[simps support test]
def reference (r : ι) (select : X r → B) (target : B → ι)
    (accept : ∀ b, X (target b) → Prop) : Constraint X where
  support := insert r (Set.range target)
  test x := accept (select (x r)) (x (target (select (x r))))

/-- The declared support suffices for the reference test. -/
theorem reference_local (r : ι) (select : X r → B) (target : B → ι)
    (accept : ∀ b, X (target b) → Prop) :
    DependsOn (reference r select target accept).test (reference r select target accept).support := by
    rw [reference_support]
    rw [← Set.iUnion_singleton_eq_range]
    apply depends_select r select (fun b => {target b}) (fun b x => accept b (x (target b)))
    exact fun b {_ _} h => congrArg (accept b) (h _ rfl)

end Constraint
end SHIGURE.Observation.Revision
