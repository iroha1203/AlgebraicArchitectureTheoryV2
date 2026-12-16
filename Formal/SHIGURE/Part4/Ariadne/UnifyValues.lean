import Formal.SHIGURE.Part4.Ariadne.UnifyEquivalence

/-! # Global recovery on original candidate names and actual operations -/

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
  (cover : Closed.Covers (fun i => (C i).U))

/-- Applying the local coordinate projection to the recovered repair returns
the given local point, with its private kernel entry. -/
theorem project_recover (a : Glue C S) (i : J) :
    (project (C i) S).obj ((recover C outside cover S).obj a) = a.point i :=
  congrArg (fun t : Glue C S => t.point i) (CategoryTheory.Functor.congr_obj
    (recover_coordinates C outside cover S) a)

/-- Read the candidate at the very same name in the recovered global repair. -/
theorem recover_candidate (a : Glue C S) (i : J) (d : L.Candidate) (hd : d.val ∈ (C i).U.edges) :
    ((recover C outside cover S).obj a).coord d.val = (C i).value (a.point i) ⟨d.val, hd⟩ := by
  rw [← candidate (C i) _ d hd, project_recover]

/-- Each global operation is exactly the one reconstructed on any member containing it. -/
theorem recover_operation (a : Glue C S) (i : J) (d : (C i).U.edges) :
    ((recover C outside cover S).obj a).op d.val =
      ((C i).get.obj (a.point i)).op d.val := by
  rw [← operation (C i) _ d, project_recover]

/-- Equality transport of a family supplies the zero vertex correction. -/
theorem transport_label {a b : Glue C S} (h : a = b) (i : J) :
    label ((Assembly.Arrow.part (eqToHom h)) i) = 0 := by
  cases h
  rfl

/-- The global comparison has precisely the specified local labels. -/
theorem recover_label {a b : Glue C S} (f : a ⟶ b) (i : J) (x : (C i).U.vertices) :
    ((recover C outside cover S).map f).vertex x.val = (label (f.part i)).val x := by
  rw [← vertex (C i) _ x]
  have he := CategoryTheory.Functor.congr_hom (recover_coordinates C outside cover S) f
  have hl := congrArg (fun g => label (Assembly.Arrow.part g i)) he
  dsimp only at hl
  rw [Assembly.Arrow.comp_part, Assembly.Arrow.comp_part, label_comp, label_comp,
    transport_label, transport_label, zero_add, add_zero] at hl
  exact congrFun (congrArg Subtype.val hl) x

end SHIGURE.Ariadne.Unify
