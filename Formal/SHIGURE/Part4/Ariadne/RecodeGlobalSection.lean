import Formal.SHIGURE.Part4.Ariadne.RecodeSection
import Formal.SHIGURE.Part4.Ariadne.RecodeRestriction

/-! # Replacing all sections without changing the scope in Theorem 11.7 -/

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
variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U)) {S : Set L.Candidate}
  (s' : ∀ i, Blocks.Section (k := k) (X := Partition.Private k L (C i).O (C i).U R)
    (V := Space.C2 k L.P (C i).U R)
    (actual k (C i).lin L (C i).O (C i).U H (C i).fixed).D)

/-- The global comparison evaluates at each member to the local translation
of the internal entry by the section difference in Step 3. -/
theorem all_sections (a : Glue C S) (i : J) :
    let C' := fun j => withSection (C j) (s' j)
    ((changeTo (charts C outside cover S) (charts C' outside cover S)).obj a).point i =
      (changeTo (localChart (C i)) (localChart (C' i))).obj (a.point i) := by
  intro C'
  let A := (recover C outside cover S).obj a
  have eq : (C i).put.obj ((Unify.restrict (C i) S).obj A) = a.point i :=
    project_recover C outside cover a i
  have h := ((C i).get_put ((Unify.restrict (C i) S).obj A)).symm.trans
    (congrArg (C i).get.obj eq)
  exact congrArg (C' i).put.obj h

/-- Keeping the cover fixed preserves each label on that member, even
if the two sections give different translations on objects. -/
theorem all_labels {a b : Glue C S} (f : a ⟶ b) (i : J) :
    let C' := fun j => withSection (C j) (s' j)
    label (((changeTo (charts C outside cover S) (charts C' outside cover S)).map f).part i) =
      label (f.part i) := by
  intro C'
  apply Subtype.ext
  funext x
  exact cross_vertex C outside cover C' outside cover f i i x.val x.property x.property

end SHIGURE.Ariadne.Recode
