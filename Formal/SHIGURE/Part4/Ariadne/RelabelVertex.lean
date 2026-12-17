import Formal.SHIGURE.Part4.Ariadne.RelabelObjects

/-! # Reidentification conditions under the comparison of Theorem 11.9

## Implementation notes

Reindex the entire dependent family of vertical automorphisms before
restricting to reidentifications. Restricting the indices to endpoints
of allowed edges would lose components at other vertices.
-/

noncomputable section
namespace SHIGURE.Ariadne.Relabel
open Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}

/-- Theorem 11.9. Transport all vertex components by the given
object isomorphisms and the bijection of vertex names. -/
def vertices (C : Comparison H H') :
    (∀ x, Vertical p (X x)) ≃ (∀ y, Vertical p (Y y)) :=
  Equiv.piCongr (W := fun x => Vertical p (X x)) (Z := fun y => Vertical p (Y y))
    C.names.vertex fun x => (Conjugate.vertical p (C.j x)).toEquiv

/-- Read the conjugation of Theorem 11.9 at a renamed vertex. -/
theorem vertices_apply (C : Comparison H H') (b : ∀ x, Vertical p (X x)) (x : V) :
    vertices C b (C.names.vertex x) = Conjugate.vertical p (C.j x) (b x) :=
  Equiv.piCongr_apply_apply (W := fun x => Vertical p (X x)) (Z := fun y => Vertical p (Y y))
    C.names.vertex (fun y => (Conjugate.vertical p (C.j y)).toEquiv) b x

/-- The marking identifies the fixed vertices of Theorem 11.9,
and conjugation preserves and reflects the identity there. -/
theorem fixed (D : Marking C L M) (b : ∀ x, Vertical p (X x)) :
    (∀ x ∈ L.P.vertices, b x = 1) ↔ ∀ y ∈ M.P.vertices, vertices C b y = 1 := by
  rw [← C.names.vertex.forall_congr_right]
  exact forall_congr' fun x => by rw [D.vertices, vertices_apply, MulEquiv.map_eq_one_iff]

/-- Cancel the endpoint isomorphisms in a reidentification square
once both operations satisfy the comparison in Theorem 11.9. -/
private theorem compare_square {U V U' V' : E} (i : U ≅ U') (j : V ≅ V')
    {f g : U ⟶ V} {f' g' : U' ⟶ V'}
    (hf : f ≫ j.hom = i.hom ≫ f') (hg : g ≫ j.hom = i.hom ≫ g')
    (a : Vertical p U) (b : Vertical p V) :
    f ≫ arrow b = arrow a ≫ g ↔
      f' ≫ arrow (Conjugate.vertical p j b) = arrow (Conjugate.vertical p i a) ≫ g' := by
  rw [← cancel_epi i.hom, ← Category.assoc i.hom f', ← hf, Category.assoc f,
    Conjugate.square, ← Category.assoc i.hom, Conjugate.square, Category.assoc (arrow a) i.hom,
    ← hg, ← Category.assoc f, ← Category.assoc (arrow a) g, cancel_mono]

/-- Theorem 11.9. The bijections on repairs and vertex components
preserve and reflect the squares over all named edges in every scope. -/
theorem squares (D : Marking C L M) (S : Set L.Candidate) (A B' : Repair H L S)
    (b : ∀ x, Vertical p (X x)) :
    (∀ e : Edge V, A.op e ≫ arrow (b e.2.1) = arrow (b e.1) ≫ B'.op e) ↔
      ∀ e : Edge W, (objects D S A).op e ≫ arrow (vertices C b e.2.1) =
        arrow (vertices C b e.1) ≫ (objects D S B').op e := by
  rw [← C.names.edges.forall_congr_right]
  apply forall_congr'
  intro e
  change _ ↔ (objects D S A).op (C.names.edges e) ≫
    arrow (vertices C b (C.names.vertex e.2.1)) =
    arrow (vertices C b (C.names.vertex e.1)) ≫ (objects D S B').op (C.names.edges e)
  rw [vertices_apply, vertices_apply]
  exact compare_square (C.j e.1) (C.j e.2.1) (op D S A e) (op D S B' e) (b e.1) (b e.2.1)

end SHIGURE.Ariadne.Relabel
