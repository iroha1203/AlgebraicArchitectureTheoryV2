import Formal.SHIGURE.Part4.Ariadne.ReassembleCoordinates

/-! # Restriction to a child in Theorem 11.7, step 5

Once the parent has been decoded, each child reads an entry of the
parent directly, with the inclusion supplied by the closed union.
-/

namespace SHIGURE.Ariadne.Replan
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  {S : Set L.Candidate}
variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (D : Chart k L H) (hc : Closed.union (fun i => (C i).U) = D.U)

/-- Theorem 11.7, step 5. For the closed union and shared edges of step 4,
this API lemma computes the correction under `Reassemble.separate` by a
single lookup, even for edges that became internal to the parent. -/
theorem separate_edge (a : D.Scoped S) (i : J) (d : (C i).U.edges) :
    ((C i).get.obj (((Reassemble.separate C outside D hc S).obj a).point i)).solve.h.val d =
      (D.get.obj a.obj).solve.h.val ⟨d.val, (Regional.inside _ hc i).2.1 d.property⟩ := by
  rw [← Reassemble.separate_get C outside D hc a i, Patch.edge_restrict]
  rfl

/-- Theorem 11.7, step 5. Under the closed union and shared edge conditions
of step 4, this API lemma reads a label of `Reassemble.separate` directly
from the parent arrow, including at vertices with no incident edge. -/
theorem separate_vertex {a b : D.Scoped S} (f : a ⟶ b) (i : J) (x : (C i).U.vertices) :
    (Fiber.label (((Reassemble.separate C outside D hc S).map f).part i)).val x =
      (Fiber.label f.hom).val ⟨x.val, (Regional.inside _ hc i).1 x.property⟩ := rfl

end SHIGURE.Ariadne.Replan
