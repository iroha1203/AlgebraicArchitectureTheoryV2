import Formal.SHIGURE.Part4.Ariadne.UnifyProject

/-! # Gluing every reidentification in (11.8)

## Implementation notes

Choose a label at each vertex, including isolated vertices. To check a
square, read both labels in a chart containing the edge. Recovery in
that chart gives the original operations, even on forbidden edges.
-/

noncomputable section
namespace SHIGURE.Ariadne.Unify
open Assembly Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
variable {S : Set L.Candidate}

/-- A local comparison intertwines the original operations at every retained edge. -/
private theorem project_square (C : Chart k L H) (A B : Repair H L S)
    (f : (project C S).obj A ⟶ (project C S).obj B) (d : C.U.edges) :
    A.op d.val ≫ R.act ((label f).val (C.U.dst d)) =
      R.act ((label f).val (C.U.src d)) ≫ B.op d.val := by
  have h := (C.get.map f).square d
  rw [operation C A d, operation C B d] at h
  exact h

variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))

include cover in
/-- Theorem 11.7, step 2. Each strictly matching family of comparisons
between projected repairs comes from a global reidentification. -/
theorem map_surjective {A B : Repair H L S} :
    Function.Surjective ((coordinates C outside S).map (X := A) (Y := B)) := by
  intro f
  let b : ∀ x, R.A x := fun x =>
    (label (f.part (cover.vertices x).choose)).val ⟨x, (cover.vertices x).choose_spec⟩
  have hb (i : J) (x : V) (hx : x ∈ (C i).U.vertices) :
      b x = (label (f.part i)).val ⟨x, hx⟩ :=
    f.agree (cover.vertices x).choose i x (cover.vertices x).choose_spec hx
  let g : Reident A B :=
    { app := fun x => R.vertical (b x)
      fixed := fun x hx =>
        ((C (cover.vertices x).choose).get.map (f.part (cover.vertices x).choose)).fixed
          ⟨x, (cover.vertices x).choose_spec⟩ hx
      square := fun d => by
        obtain ⟨i, hd⟩ := cover.edges d
        obtain ⟨hs, ht⟩ := (C i).U.edge d hd
        rw [hb i _ ht, hb i _ hs]
        exact project_square (C i) A B (f.part i) ⟨d, hd⟩ }
  refine ⟨g, Arrow.ext fun i => ?_⟩
  apply Fiber.hom_ext
  apply Subtype.ext
  funext x
  exact hb i x.val x.property

end SHIGURE.Ariadne.Unify
