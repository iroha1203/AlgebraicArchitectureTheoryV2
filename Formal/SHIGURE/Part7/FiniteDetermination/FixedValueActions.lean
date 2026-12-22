import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAdmission

/-! # Fixed values in finite native problems (Theorem 23.2)

## Implementation notes

A tagged state on a fixed sort has a common name across the prescribed
theory labels. The name includes the fixed sort. On one label equality
of names recovers the actual state. This permits different finite codings
at different labels, and checks a candidate action with the same test
for changes, diagram edges, fixed identifications and comparisons.
We impose the test on both directions of an isomorphism. A single map
can send an ordinary state to a fixed sort, so imposing equality of the
whole optional name function on arbitrary maps would be too strong.

The underlying search on the ambient models still checks all operation
graphs, including observations. With these fixed names their output
component is forced to be the identity, as in Chapters 2 and 7.
-/

universe u v w t

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Labeling

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}

/-- The declared observation and parameter values. Only the finite images of these
tables are inspected. Different fixed sorts use disjoint sets of names at a label. -/
structure ValueNames (L : Labeling.{u,v,w} I) where
  /-- Common names of the fixed entries, including their sorts. -/
  Name : Type t
  /-- Equality on the prescribed names. -/
  equal : DecidableEq Name
  /-- A partial naming, defined precisely at the fixed sorts. -/
  name : ∀ i, (L.input i).Tagged → Option Name
  /-- The frame declares exactly the values to be fixed. -/
  defined : ∀ i x, (name i x).isSome = true ↔ x.1 ∈ (L.input i).frame.fixed
  /-- Fixed names distinguish the actual elements of the actual carriers. -/
  unique : ∀ i x y c, name i x = some c → name i y = some c → x = y

namespace ValueNames

variable (d : ValueNames.{u,v,w,t} L) {i j k : I}

/-- The state map acts as the prescribed identity on each named value. -/
def Keeps (i j : I) (f : (L.input i).Tagged → (L.input j).Tagged) : Prop :=
  ∀ x c, d.name i x = some c → d.name j (f x) = some c

/-- Test the source at every sort and value, without searching the set of names. -/
def test (i j : I) (f : (L.input i).Tagged → (L.input j).Tagged) : Bool :=
  letI := d.equal
  (L.input i).tagged.values.all fun x =>
    match d.name i x with
    | none => true
    | some c => decide (d.name j (f x) = some c)

/-- The executable check is equivalent to preservation at all fixed values. -/
theorem test_iff (i j : I) (f : (L.input i).Tagged → (L.input j).Tagged) :
    d.test i j f = true ↔ d.Keeps i j f := by
  letI := d.equal
  unfold test Keeps
  rw [all_iff]
  apply forall_congr'
  intro x
  cases h : d.name i x <;> simp

/-- Each fixed value is fixed by an endomorphism in the literal sense. -/
theorem fixes {f : (L.input i).Tagged → (L.input i).Tagged}
    (hf : d.Keeps i i f) (x : (L.input i).Tagged)
    (h : x.1 ∈ (L.input i).frame.fixed) : f x = x := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((d.defined i x).mpr h)
  exact d.unique i _ _ _ (hf x c hc) hc

/-- The endomorphism test uses exactly the diagonal on every designated sort. -/
theorem keeps_self_iff (i : I) (f : (L.input i).Tagged → (L.input i).Tagged) :
    d.Keeps i i f ↔ ∀ x, x.1 ∈ (L.input i).frame.fixed → f x = x := by
  refine ⟨d.fixes, fun h x c hx => ?_⟩
  rw [h x ((d.defined i x).mp (by rw [hx]; rfl)), hx]

/-- The actual identity table preserves all named values. -/
theorem keeps_id (i : I) : d.Keeps i i id := fun _ _ h => h

/-- Named identities compose even between different theory labels. -/
theorem keeps_comp {f : (L.input i).Tagged → (L.input j).Tagged}
    {g : (L.input j).Tagged → (L.input k).Tagged}
    (hf : d.Keeps i j f) (hg : d.Keeps j k g) : d.Keeps i k (g ∘ f) :=
  fun x c hx => hg _ c (hf x c hx)

variable {x y z : L.Node}

/-- Both directions of a comparison must preserve the declared fixed values. -/
def Preserves (f : x ⟶ y) : Prop :=
  d.Keeps x.index y.index (Node.forward f) ∧ d.Keeps y.index x.index (Node.backward f)

/-- Execute both checks on the original forward and reverse tables. -/
def check (f : x ⟶ y) : Bool :=
  d.test x.index y.index (Node.forward f) && d.test y.index x.index (Node.backward f)

/-- The finite check reads exactly the two semantic fixed-value requirements. -/
theorem check_iff (f : x ⟶ y) : d.check f = true ↔ d.Preserves f := by
  rw [check, Bool.and_eq_true, test_iff, test_iff, Preserves]

/-- Forward and backward can equivalently be read along the two groupoid arrows. -/
theorem preserves_iff (f : x ⟶ y) :
    d.Preserves f ↔ d.Keeps x.index y.index (Node.forward f) ∧
      d.Keeps y.index x.index (Node.forward (Groupoid.inv f)) := by
  change _ ↔ _ ∧ d.Keeps y.index x.index (Node.forward (Node.reverse f))
  rw [Node.forward_reverse, Preserves]

/-- The identity comparison passes both checks. -/
theorem preserves_id (x : L.Node) : d.Preserves (𝟙 x) := by
  rw [preserves_iff, show Groupoid.inv (𝟙 x) = 𝟙 x by simp,
    show Node.forward (𝟙 x) = id from Node.forward_identity x]
  exact ⟨d.keeps_id _, d.keeps_id _⟩

/-- Fixed-value comparisons are closed under reversal. -/
theorem preserves_inv {f : x ⟶ y} (hf : d.Preserves f) : d.Preserves (Groupoid.inv f) := by
  rw [preserves_iff, show Groupoid.inv (Groupoid.inv f) = f by simp]
  exact ((d.preserves_iff f).mp hf).symm

/-- Composite comparisons preserve both prescribed value maps. -/
theorem preserves_comp {f : x ⟶ y} {g : y ⟶ z}
    (hf : d.Preserves f) (hg : d.Preserves g) : d.Preserves (f ≫ g) := by
  rw [preserves_iff, show Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f by simp]
  have m {a b c : L.Node} (r : a ⟶ b) (s : b ⟶ c) :
      Node.forward (r ≫ s) = Node.forward s ∘ Node.forward r := Node.forward_compose r s
  rw [m, m]
  exact ⟨d.keeps_comp hf.1 hg.1, d.keeps_comp ((d.preserves_iff g).mp hg).2
    ((d.preserves_iff f).mp hf).2⟩

/-- Only comparisons over the fixed data occur, with their allowed theory labels. -/
def arrows (K : Catalogue I) (x y : L.Node) : Enumeration {f : x ⟶ y // d.Preserves f} :=
  select (Node.arrows K x y) d.check d.check_iff

end ValueNames

end SHIGURE.FiniteDetermination.Search
