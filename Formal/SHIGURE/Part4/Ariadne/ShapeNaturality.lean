import Formal.SHIGURE.Part4.Ariadne.ShapeDiagram
import Formal.SHIGURE.Part4.Ariadne.ShapeRead

/-! # Naturality on the generators of Proposition 11.5a

## Implementation notes

The inverse relations in the presentation make each comparison an
isomorphism. Thus its forward square determines its backward square
even for noninvertible components. We extend squares along paths and
use the quotient's lifting property to keep the given vertex components.
-/

noncomputable section
namespace SHIGURE.Ariadne.Shape
open CategoryTheory
universe u v w t s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {K : Cells.{u,v,s,r} V} (F G : J K ⥤ E)
  (a : ∀ x : V, F.obj (vertex K x) ⟶ G.obj (vertex K x))

section
variable
  (hedge : ∀ {x y : V} (e : x ⟶ y),
    F.map ((project K).map (letter K (.edge e))) ≫ a y =
      a x ≫ G.map ((project K).map (letter K (.edge e))))
  (hcmp : ∀ f : K.F,
    F.map ((project K).map (letter K (.forward f))) ≫ a (K.tgt f) =
      a (K.tgt f) ≫ G.map ((project K).map (letter K (.forward f))))

/-- Extend the edge and comparison squares of Proposition 11.5a
to a natural transformation of the two actual diagrams. -/
def natTransOfGenerators : F ⟶ G := by
  have hletter : ∀ {x y : V} (e : Letter K x y),
      F.map ((project K).map (letter K e)) ≫ a y =
        a x ≫ G.map ((project K).map (letter K e)) := by
    intro x y e
    cases e with
    | edge e => exact hedge e
    | forward f => exact hcmp f
    | backward f =>
      change (F.mapIso (comparison K f)).inv ≫ a (K.tgt f) =
        a (K.tgt f) ≫ (G.mapIso (comparison K f)).inv
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact (hcmp f).symm
  refine CategoryTheory.Quotient.natTransLift (Rel K) (F := F) (G := G)
    { app := fun x => a x, naturality := ?_ }
  intro x y p
  refine Paths.induction (V := Node K) (fun {i j} q =>
    (project K ⋙ F).map q ≫ a j = a i ≫ (project K ⋙ G).map q) ?_ ?_ p
  · intro i
    exact (congrArg (· ≫ a i) ((project K ⋙ F).map_id (node K i))).trans
      ((Category.id_comp (a i)).trans ((Category.comp_id (a i)).symm.trans
        (congrArg (a i ≫ ·) ((project K ⋙ G).map_id (node K i)).symm)))
  · intro i j k q e ih
    have he : (project K ⋙ F).map ((Paths.of (Node K)).map e) ≫ a ((Paths.of (Node K)).obj k) =
        a ((Paths.of (Node K)).obj j) ≫ (project K ⋙ G).map ((Paths.of (Node K)).map e) :=
      hletter (x := j) (y := k) e
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, he, ← Category.assoc,
      ih, Category.assoc]

/-- The extension in Proposition 11.5a preserves every specified component. -/
@[simp] theorem natTransOfGenerators_app (x : V) :
    (natTransOfGenerators F G a hedge hcmp).app (vertex K x) = a x := rfl

end

/-- In Proposition 11.5a the edge and forward comparison squares are
necessary and sufficient for naturality on every arrow of the presentation. -/
theorem naturality_iff :
    (∀ (x y : V) (p : vertex K x ⟶ vertex K y), F.map p ≫ a y = a x ≫ G.map p) ↔
    (∀ {x y : V} (e : x ⟶ y),
      F.map ((project K).map (letter K (.edge e))) ≫ a y =
        a x ≫ G.map ((project K).map (letter K (.edge e)))) ∧
    (∀ f : K.F,
      F.map ((project K).map (letter K (.forward f))) ≫ a (K.tgt f) =
        a (K.tgt f) ≫ G.map ((project K).map (letter K (.forward f)))) := by
  constructor
  · intro h
    exact ⟨fun {x y} e => h x y ((project K).map (letter K (.edge e))),
      fun f => h (K.tgt f) (K.tgt f) ((project K).map (letter K (.forward f)))⟩
  · rintro ⟨hedge, hcmp⟩ x y p
    exact (natTransOfGenerators F G a hedge hcmp).naturality p

/-- Vertex components determine a transformation uniquely, so extending
the components of a transformation in Proposition 11.5a recovers it. -/
theorem natTrans_ext {F G : J K ⥤ E} {α β : F ⟶ G}
    (h : ∀ x : V, α.app (vertex K x) = β.app (vertex K x)) : α = β :=
  NatTrans.ext (funext fun x => h x.as)

end SHIGURE.Ariadne.Shape
