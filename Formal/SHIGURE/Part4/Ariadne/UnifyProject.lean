import Formal.SHIGURE.Part4.Ariadne.UnifyData

/-! # The global coordinate functor in (11.8) -/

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
variable {S T : Set L.Candidate}
variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)

/-- The points agree because recovering them returns a single correction. -/
def family (A : Repair H L S) : Glue C S where
  point i := (project (C i) S).obj A
  allowed i := allowed (C i) A
  agree := (agree_iff C outside _).mpr fun i j d hi hj =>
    (correction (C i) A ⟨d, hi⟩).trans (correction (C j) A ⟨d, hj⟩).symm

/-- Apply local coordinates simultaneously to all operations and comparisons. -/
def coordinates (S : Set L.Candidate) : Repair H L S ⥤ Glue C S where
  obj := family C outside
  map f :=
    { part := fun i => (project (C i) S).map f
      agree := fun _ _ _ _ _ => rfl }
  map_id _ := Arrow.ext fun i => (project (C i) S).map_id _
  map_comp f g := Arrow.ext fun i => (project (C i) S).map_comp f g

variable (cover : Closed.Covers (fun i => (C i).U))

include cover in
/-- The edge names in a cover detect every operation. -/
theorem coordinates_injective :
    Function.Injective (coordinates C outside S).obj := by
  intro A B h
  apply Repair.ext
  funext d
  obtain ⟨i, hi⟩ := cover.edges d
  have he := congrArg (fun t : Glue C S => ((C i).get.obj (t.point i)).op d) h
  exact (operation (C i) A ⟨d, hi⟩).symm.trans (he.trans (operation (C i) B ⟨d, hi⟩))

include cover in
/-- Even isolated vertices occur, so no reidentification is lost. -/
theorem map_injective {A B : Repair H L S} :
    Function.Injective ((coordinates C outside S).map (X := A) (Y := B)) := by
  intro f g h
  apply Reident.ext
  intro x
  obtain ⟨i, hi⟩ := cover.vertices x
  exact congrArg (fun t : family C outside A ⟶ family C outside B =>
    ((C i).get.map (t.part i)).app ⟨x, hi⟩) h

end SHIGURE.Ariadne.Unify
