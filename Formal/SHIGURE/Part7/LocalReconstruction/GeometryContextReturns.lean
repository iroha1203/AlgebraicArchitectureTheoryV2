import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCoverage
import Mathlib.CategoryTheory.Equivalence

/-! # Two context graphs and comparison up to isomorphism (Example 22.2b)

## Implementation notes

An equivalence need only return a name isomorphic to the original one.
Its backward functor is recorded independently since two different returns
can have the same forward graph. We test the two composites by asking for
arrows at each name, inverse equations, and naturality on each arrow.
These tests do not presuppose an equivalence. On preorders the arrows and
all coherence data are unique whenever they exist.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry.OnArrows

open CategoryTheory

variable {C D H : Type u} {E : C → C → Type u} {F : D → D → Type u}
  {G : H → H → Type u} {s : Composition E} {t : Composition F} {r : Composition G}

/-- Arrow-by-arrow tests for a composite to return all context names naturally. -/
def Undo (a : OnArrows E E) (s : Composition E) : Prop :=
  ∃ (out : ∀ i, E i (a.obj i)) (back : ∀ i, E (a.obj i) i),
    (∀ i, s.mul (out i) (back i) = s.unit i) ∧
    (∀ i, s.mul (back i) (out i) = s.unit (a.obj i)) ∧
    ∀ {i j} (x : E i j), s.mul x (out j) = s.mul (out i) (a.map x)

/-- A coherent inverse pair of graphs and the two tests on their composites. -/
structure Returns (f : OnArrows E F) (b : OnArrows F E)
    (s : Composition E) (t : Composition F) : Prop where
  /-- The recorded forward action preserves both operations. -/
  forward : f.Preserves s t
  /-- The backward action is checked on target arrows. -/
  reverse : b.Preserves t s
  /-- Return at each source name. -/
  left : (f.comp b).Undo s
  /-- Return at every target, including those outside the image on names. -/
  right : (b.comp f).Undo t

/-- These are exactly the equations for the components of a natural isomorphism. -/
theorem undo_iff {a : OnArrows E E} (h : a.Preserves s s) (hs : s.Valid) :
    letI := s.category hs
    a.Undo s ↔ Nonempty (𝟭 C ≅ a.functor h hs hs) := by
  letI := s.category hs
  constructor
  · rintro ⟨i, j, l, r, n⟩
    exact ⟨NatIso.ofComponents (fun x => ⟨i x, j x, l x, r x⟩) (fun z => n z)⟩
  · rintro ⟨e⟩
    exact ⟨e.hom.app, e.inv.app, fun i => e.hom_inv_id_app i,
      fun i => e.inv_hom_id_app i, fun x => e.hom.naturality x⟩

/-- In a preorder, two arrows at every name suffice for the two inverse
equations and all naturality tests. -/
theorem undo_iff_thin (a : OnArrows E E) (s : Composition E)
    (h : ∀ i j, Subsingleton (E i j)) :
    a.Undo s ↔ ∀ i, Nonempty (E i (a.obj i)) ∧ Nonempty (E (a.obj i) i) := by
  constructor
  · rintro ⟨p, q, _⟩ i
    exact ⟨⟨p i⟩, ⟨q i⟩⟩
  · intro e
    exact ⟨fun i => (e i).1.some, fun i => (e i).2.some, fun i => (h i i).elim _ _,
      fun _ => (h _ _).elim _ _, fun _ => (h _ _).elim _ _⟩

/-- Both context directions and the two natural comparisons are derived from the tests. -/
def Returns.equivalence {f : OnArrows E F} {b : OnArrows F E} (h : Returns f b s t)
    (hs : s.Valid) (ht : t.Valid) :
    letI := s.category hs
    letI := t.category ht
    C ≌ D := by
  letI := s.category hs
  letI := t.category ht
  exact CategoryTheory.Equivalence.mk (f.functor h.forward hs ht) (b.functor h.reverse ht hs)
    ((undo_iff (h.forward.comp h.reverse) hs).mp h.left).some
    ((undo_iff (h.reverse.comp h.forward) ht).mp h.right).some.symm

/-- Diagonal graphs satisfy both return tests. -/
theorem returns_id (hs : s.Valid) : Returns (identity E) (identity E) s s := by
  have h : ((identity E).comp (identity E)).Undo s :=
    ⟨s.unit, s.unit, fun i => hs.left _, fun i => hs.right _,
      fun x => (hs.right x).trans (hs.left x).symm⟩
  exact ⟨preserves_id s, preserves_id s, h, h⟩

/-- Forward graphs compose in order, return graphs compose in reverse order.
Composition of the reconstructed equivalences supplies the required point equations. -/
theorem Returns.comp {f : OnArrows E F} {b : OnArrows F E}
    {g : OnArrows F G} {c : OnArrows G F}
    (h : Returns f b s t) (k : Returns g c t r)
    (hs : s.Valid) (ht : t.Valid) (hr : r.Valid) :
    Returns (f.comp g) (c.comp b) s r := by
  letI := s.category hs
  letI := t.category ht
  letI := r.category hr
  let e := (h.equivalence hs ht).trans (k.equivalence ht hr)
  have l := h.forward.comp k.forward
  have j := k.reverse.comp h.reverse
  exact ⟨l, j, (undo_iff (l.comp j) hs).mpr ⟨e.unitIso⟩,
    (undo_iff (j.comp l) hr).mpr ⟨e.counitIso.symm⟩⟩

end SHIGURE.Reconstruction.Geometry.OnArrows
