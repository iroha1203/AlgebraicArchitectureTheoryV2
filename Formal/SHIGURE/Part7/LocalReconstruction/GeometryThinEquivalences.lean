import Formal.SHIGURE.Part7.LocalReconstruction.GeometryContextReturns
import Mathlib.CategoryTheory.Thin

/-! # Recovering every context equivalence on preorders (Example 22.2b)

## Implementation notes

The input is a pair of graph tables including their actions on arrows.
The return tests are point conditions on the underlying composition.
For preorders a natural isomorphism between given functors is unique,
so no choice of its components is lost in passing to the two graph tables.
This does not require that isomorphic context names be equal.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry.OnArrows

open CategoryTheory

/-- In thin categories the unit and counit supply no additional choice once
both functors are fixed. They are used in constructing the equivalence. -/
private theorem thin_ext {C D : Type u} [Category.{u} C] [Category.{u} D]
    [Quiver.IsThin C] [Quiver.IsThin D] {a b : C ≌ D}
    (h : a.functor = b.functor) (k : a.inverse = b.inverse) : a = b := by
  cases a with
  | mk' f g i j h₁ =>
    cases b with
    | mk' f' g' i' j' h₂ =>
      change f = f' at h
      change g = g' at k
      cases h
      cases k
      cases Subsingleton.elim i i'
      cases Subsingleton.elim j j'
      rfl

variable {C D : Type u} {E : C → C → Type u} {F : D → D → Type u}
  {s : Composition E} {t : Composition F}

/-- Forget only the proofs of functoriality, keeping the actions on all arrows. -/
def actions (hs : s.Valid) (ht : t.Valid) :
    letI := s.category hs
    letI := t.category ht
    (C ⥤ D) → OnArrows E F := by
  letI := s.category hs
  letI := t.category ht
  exact fun f => ⟨f.obj, f.map⟩

/-- A functor satisfies both graph equations. -/
theorem preserves_actions (hs : s.Valid) (ht : t.Valid) :
    letI := s.category hs
    letI := t.category ht
    ∀ f : C ⥤ D, (actions hs ht f).Preserves s t := by
  letI := s.category hs
  letI := t.category ht
  exact fun f => ⟨f.map_id, f.map_comp⟩

/-- An actual equivalence passes both return tests with its specified inverse. -/
theorem returns_actions (hs : s.Valid) (ht : t.Valid) :
    letI := s.category hs
    letI := t.category ht
    ∀ e : C ≌ D, Returns (actions hs ht e.functor) (actions ht hs e.inverse) s t := by
  letI := s.category hs
  letI := t.category ht
  intro e
  have h := preserves_actions hs ht e.functor
  have k := preserves_actions ht hs e.inverse
  exact ⟨h, k, (undo_iff (h.comp k) hs).mpr ⟨e.unitIso⟩,
    (undo_iff (k.comp h) ht).mpr ⟨e.counitIso.symm⟩⟩

/-- Exact recovery on preorders with the original object names, both functors,
both actions, and the given unit and counit. -/
def equivalences (hs : s.Valid) (ht : t.Valid)
    (hc : ∀ i j, Subsingleton (E i j)) (hd : ∀ i j, Subsingleton (F i j)) :
    letI := s.category hs
    letI := t.category ht
    Rows.{u,u} (C ≌ D) := by
  letI := s.category hs
  letI := t.category ht
  letI : Quiver.IsThin C := hc
  letI : Quiver.IsThin D := hd
  let data := ((rows E F).pair (rows F E)).check fun p => p.1.Returns p.2 s t
  exact data.pack
    { toFun := fun p => p.property.equivalence hs ht
      invFun := fun e => ⟨(actions hs ht e.functor, actions ht hs e.inverse),
        returns_actions hs ht e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => thin_ext rfl rfl }

/-- In particular the tests recover the unit and counit of an arbitrary supplied
context equivalence exactly, even when either graph identifies isomorphic names. -/
theorem recover_equivalence (hs : s.Valid) (ht : t.Valid)
    (hc : ∀ i j, Subsingleton (E i j)) (hd : ∀ i j, Subsingleton (F i j)) :
    letI := s.category hs
    letI := t.category ht
    ∀ e : C ≌ D, (returns_actions hs ht e).equivalence hs ht = e := by
  letI := s.category hs
  letI := t.category ht
  letI : Quiver.IsThin C := hc
  letI : Quiver.IsThin D := hd
  exact fun _ => thin_ext rfl rfl

/-- The two name entries of an accepted table are the forward and backward
object actions, respectively. -/
theorem equivalences_slots (hs : s.Valid) (ht : t.Valid)
    (hc : ∀ i j, Subsingleton (E i j)) (hd : ∀ i j, Subsingleton (F i j))
    (p : (equivalences hs ht hc hd).Data) (i : C) (j : D) :
    letI := s.category hs
    letI := t.category ht
    let e := (equivalences hs ht hc hd).assemble p
    (p.val.1.1.graph () i j ↔ e.functor.obj i = j) ∧
      (p.val.2.1.graph () j i ↔ e.inverse.obj j = i) :=
  ⟨FunctionGraph.mem_iff _ _ _, FunctionGraph.mem_iff _ _ _⟩

end SHIGURE.Reconstruction.Geometry.OnArrows
