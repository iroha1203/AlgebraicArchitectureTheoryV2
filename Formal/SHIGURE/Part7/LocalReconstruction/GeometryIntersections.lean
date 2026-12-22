import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCoverRows

/-! # Overlaps determined by common refinements (Example 22.2b)

## Implementation notes

A specified diagram with parallel arrows need only satisfy its stated
face equations. For contexts ordered by refinement, the overlap is
additionally a choice on every triple of names. Its projections and
universal property are tested as existence of arrows. In a preorder
this gives the actual unique lift. The tests also identify the
designated pair and check the chosen triple up to mutual refinement,
without assuming that equivalent names are equal.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry.Overlap

variable {N C : Type u} {E : C → C → Type u}

/-- The table assigns a name to each triple, including triples outside any chosen cover. -/
abbrev Rule (C : Type u) := C × C × C → C

/-- Primitive conditions on a selected common-refinement rule. -/
structure Valid (d : Coverage N E) (m : Rule C) : Prop where
  /-- The selected name refines the inputs and hence their common base. -/
  lower : ∀ b x y, E x b → E y b →
    Nonempty (E (m (b, x, y)) x) ∧ Nonempty (E (m (b, x, y)) y) ∧
      Nonempty (E (m (b, x, y)) b)
  /-- Every common refinement has a map into the named result. -/
  lift : ∀ b x y z, E x b → E y b → E z x → E z y → Nonempty (E z (m (b, x, y)))
  /-- Each designated pair is the selected overlap of the actual patches. -/
  pair : ∀ p, d.chosen p → ∀ i j, p.pair i j = m (p.root, p.piece i, p.piece j)
  /-- The iterated overlap refines the named triple. Its other direction
  follows from the specified face arrows. -/
  triple : ∀ p, d.chosen p → ∀ i j k,
    Nonempty (E (m (p.root, p.pair i j, p.piece k)) (p.triple i j k))

/-- Reconstruct a full overlap rule from the graph of its selected names. -/
def rows (d : Coverage N E) : Rows {m : Rule C // Valid d m} :=
  (Rows.graph (C × C × C) C).check (Valid d)

/-- The candidate graph bit on each quadruple recovers the actual chosen name. -/
theorem candidate_iff (d : Coverage N E) (t : (rows d).Data) (b x y z : C) :
    t.val.graph () (b, x, y) z ↔ ((rows d).assemble t).val (b, x, y) = z :=
  t.val.graph_iff () _ _

variable {d : Coverage N E} {m : Rule C}

/-- Every common refinement maps to the designated pair. -/
theorem Valid.pair_lift (h : Valid d m) {p : Cover E} (hp : d.chosen p)
    {i j : p.Index} {z : C} (l : E z (p.piece i)) (r : E z (p.piece j)) :
    Nonempty (E z (p.pair i j)) := by
  rw [h.pair p hp i j]
  exact h.lift _ _ _ _ (p.inclusion i) (p.inclusion j) l r

/-- For a preorder this is the universal property with the actual two projection equations. -/
theorem Valid.unique_lift (h : Valid d m) (s : Composition E)
    [∀ a b, Subsingleton (E a b)] {p : Cover E} (hp : d.chosen p)
    {i j : p.Index} {z : C} (l : E z (p.piece i)) (r : E z (p.piece j)) :
    ∃! a : E z (p.pair i j), s.mul a (p.left i j) = l ∧ s.mul a (p.right i j) = r := by
  obtain ⟨a⟩ := h.pair_lift hp l r
  exact ⟨a, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩

/-- The designated triple and the iterated pair mutually refine each other. -/
theorem Valid.triple_iff (h : Valid d m) (s : Composition E)
    {p : Cover E} (hp : d.chosen p) (i j k : p.Index) (z : C) :
    Nonempty (E z (p.triple i j k)) ↔
      Nonempty (E z (m (p.root, p.pair i j, p.piece k))) := by
  constructor
  · rintro ⟨a⟩
    exact h.lift _ _ _ _ (s.mul (p.left i j) (p.inclusion i)) (p.inclusion k)
      (s.mul a (p.first i j k)) (s.mul a (s.mul (p.last i j k) (p.right j k)))
  · rintro ⟨a⟩
    obtain ⟨b⟩ := h.triple p hp i j k
    exact ⟨s.mul a b⟩

end SHIGURE.Reconstruction.Geometry.Overlap
