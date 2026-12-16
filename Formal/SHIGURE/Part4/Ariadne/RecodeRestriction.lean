import Formal.SHIGURE.Part4.Ariadne.RecodeCover
import Formal.SHIGURE.Part4.Ariadne.UnifyNatural

/-! # Changing covers by restriction of the same actual operations -/

noncomputable section
namespace SHIGURE.Ariadne.Recode
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Unify
variable {J' : Type*} {S T : Set L.Candidate}
  (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))
  (C' : J' → Chart k L H)
  (out' : ∀ i j, j ≠ i → (C' j).U.edges ⊆ (C' i).O)
  (cov' : Closed.Covers (fun i => (C' i).U))

/-- Step 3 uses restriction of the original recovered object to the new member. -/
theorem at_member (a : Glue C S) (j : J') :
    ((changeTo (charts C outside cover S) (charts C' out' cov' S)).obj a).point j =
      (C' j).put.obj ((Unify.restrict (C' j) S).obj ((recover C outside cover S).obj a)) := rfl

/-- Read the same candidate at any two occurrences across the two covers. -/
theorem cross_candidate (a : Glue C S) (i : J) (j : J') (d : L.Candidate)
    (hi : d.val ∈ (C i).U.edges) (hj : d.val ∈ (C' j).U.edges) :
    (C' j).value (((changeTo (charts C outside cover S) (charts C' out' cov' S)).obj a).point j)
      ⟨d.val, hj⟩ = (C i).value (a.point i) ⟨d.val, hi⟩ :=
  (candidate (C' j) ((recover C outside cover S).obj a) d hj).trans
    (recover_candidate C outside cover a i d hi)

/-- Even a newly private edge has the original operation. -/
theorem cross_operation (a : Glue C S) (i : J) (j : J') (d : Edge V)
    (hi : d ∈ (C i).U.edges) (hj : d ∈ (C' j).U.edges) :
    ((C' j).get.obj
      (((changeTo (charts C outside cover S) (charts C' out' cov' S)).obj a).point j)).op d =
      ((C i).get.obj (a.point i)).op d :=
  (operation (C' j) ((recover C outside cover S).obj a) ⟨d, hj⟩).trans
    (recover_operation C outside cover a i ⟨d, hi⟩)

/-- Comparisons also restrict the recovered vertex components to the new members. -/
theorem cross_vertex {a b : Glue C S} (f : a ⟶ b) (i : J) (j : J') (v : V)
    (hi : v ∈ (C i).U.vertices) (hj : v ∈ (C' j).U.vertices) :
    (label (((changeTo (charts C outside cover S) (charts C' out' cov' S)).map f).part j)).val
      ⟨v, hj⟩ = (label (f.part i)).val ⟨v, hi⟩ :=
  (vertex (C' j) ((recover C outside cover S).map f) ⟨v, hj⟩).trans
    (recover_label C outside cover f i ⟨v, hi⟩)

/-- Changing covers before or after enlarging the permission set gives the same functor. -/
theorem cross_natural (h : S ⊆ T) :
    widen C h ⋙ changeTo (charts C outside cover T) (charts C' out' cov' T) =
      changeTo (charts C outside cover S) (charts C' out' cov' S) ⋙ widen C' h :=
  natural (charts C outside cover S) (charts C' out' cov' S)
    (charts C outside cover T) (charts C' out' cov' T) (widen C h)
    (repairInclusion L H h) (widen C' h)
    (recover_natural C outside cover h) (coordinates_natural C' out' h).symm

end SHIGURE.Ariadne.Recode
