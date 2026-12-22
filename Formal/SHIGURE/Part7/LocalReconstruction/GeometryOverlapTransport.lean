import Formal.SHIGURE.Part7.LocalReconstruction.GeometryContextReturns
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryIntersections

/-! # Comparing the chosen intersections at target names (Example 22.2b)

## Implementation notes

One query uses the return graph three times and the forward graph once.
In a preorder the comparison of the two resulting names is mutual refinement.
More generally we test the existence of arrows whose two products are the
specified identities. Isomorphic context names need not be equal.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

variable {C D H : Type u} {E : C → C → Type u} {F : D → D → Type u}
  {G : H → H → Type u} {s : Composition E} {t : Composition F} {r : Composition G}

namespace Composition

/-- Two given names are isomorphic when a pair of arrows satisfies both inverse tests. -/
def Linked (s : Composition E) (i j : C) : Prop :=
  ∃ (a : E i j) (b : E j i), s.mul a b = s.unit i ∧ s.mul b a = s.unit j

/-- The test is exactly the existence of an isomorphism in the actual category. -/
theorem linked_iff_iso (hs : s.Valid) (i j : C) :
    letI := s.category hs
    s.Linked i j ↔ Nonempty (i ≅ j) := by
  letI := s.category hs
  constructor
  · rintro ⟨a, b, x, y⟩
    exact ⟨⟨a, b, x, y⟩⟩
  · rintro ⟨a⟩
    exact ⟨a.hom, a.inv, a.hom_inv_id, a.inv_hom_id⟩

/-- On preorders both order cells are necessary and sufficient. -/
theorem linked_iff_thin (s : Composition E) (h : ∀ i j, Subsingleton (E i j)) (i j : C) :
    s.Linked i j ↔ Nonempty (E i j) ∧ Nonempty (E j i) := by
  constructor
  · rintro ⟨a, b, _⟩
    exact ⟨⟨a⟩, ⟨b⟩⟩
  · rintro ⟨⟨a⟩, ⟨b⟩⟩
    exact ⟨a, b, (h i i).elim _ _, (h j j).elim _ _⟩

/-- The inverse tests remain valid after applying a functor. -/
theorem Linked.map {i j : C} (h : s.Linked i j) {f : OnArrows E F} (p : f.Preserves s t) :
    t.Linked (f.obj i) (f.obj j) := by
  obtain ⟨a, b, x, y⟩ := h
  exact ⟨f.map a, f.map b,
    (p.mul a b).symm.trans ((congrArg f.map x).trans (p.unit i)),
    (p.mul b a).symm.trans ((congrArg f.map y).trans (p.unit j))⟩

/-- A composite of comparison pairs again passes both inverse tests. -/
theorem Linked.trans {i j k : C} (h : s.Linked i j) (l : s.Linked j k) (hs : s.Valid) :
    s.Linked i k := by
  letI := s.category hs
  obtain ⟨a⟩ := (linked_iff_iso hs i j).mp h
  obtain ⟨b⟩ := (linked_iff_iso hs j k).mp l
  exact (linked_iff_iso hs i k).mpr ⟨a ≪≫ b⟩

end Composition

namespace Overlap

/-- At each target triple, compare the direct choice with the image of the choice
at its three back-translated names. -/
def Transport (a : Rule C) (b : Rule D) (f : OnArrows E F) (g : OnArrows F E)
    (t : Composition F) : Prop :=
  ∀ i j k, t.Linked (f.obj (a (g.obj i, g.obj j, g.obj k))) (b (i, j, k))

/-- Identity comparisons use the two diagonal arrows at the chosen name. -/
theorem transport_id (a : Rule C) (hs : s.Valid) :
    Transport a a (OnArrows.identity E) (OnArrows.identity E) s :=
  fun _ _ _ => ⟨s.unit _, s.unit _, hs.left _, hs.left _⟩

/-- Applying the second functor to the first isomorphism gives exactly the
intermediate comparison at the triple selected by the second return graph. -/
theorem Transport.comp {a : Rule C} {b : Rule D} {c : Rule H}
    {f : OnArrows E F} {g : OnArrows F E} {p : OnArrows F G} {q : OnArrows G F}
    (h : Transport a b f g t) (l : Transport b c p q r)
    (hp : p.Preserves t r) (hr : r.Valid) :
    Transport a c (f.comp p) (q.comp g) r :=
  fun i j k => ((h (q.obj i) (q.obj j) (q.obj k)).map hp).trans (l i j k) hr

/-- The two actual arrows in a preorder are tested on all six graph slots,
including the three uses of the backward context graph. -/
theorem transport_iff_graph (e : ∀ i j, Subsingleton (F i j))
    (a : (Rows.graph (C × C × C) C).Data) (b : (Rows.graph (D × D × D) D).Data)
    (f : (OnArrows.rows E F).Data) (g : (OnArrows.rows F E).Data) (t : Composition F) :
    Transport ((Rows.graph _ _).assemble a) ((Rows.graph _ _).assemble b)
        ((OnArrows.rows _ _).assemble f) ((OnArrows.rows _ _).assemble g) t ↔
      ∀ i j k x y z u v w, g.1.graph () i x → g.1.graph () j y → g.1.graph () k z →
        a.graph () (x,y,z) u → b.graph () (i,j,k) v → f.1.graph () u w →
        Nonempty (F w v) ∧ Nonempty (F v w) := by
  simp only [FunctionGraph.mem_iff]
  constructor
  · rintro h i j k _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    exact (t.linked_iff_thin e _ _).mp (h i j k)
  · intro h i j k
    exact (t.linked_iff_thin e _ _).mpr (h i j k _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)

end Overlap

end SHIGURE.Reconstruction.Geometry
