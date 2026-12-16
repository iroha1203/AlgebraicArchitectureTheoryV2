import Formal.SHIGURE.Part4.Ariadne.ReassembleEquivalence
import Formal.SHIGURE.Part4.Ariadne.UnifyNatural

/-! # Enlarging the permission set commutes with intermediate assembly -/

noncomputable section
namespace SHIGURE.Ariadne.Reassemble
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Recode
variable {W : Closed K} {S T : Set L.Candidate}
variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (D : Chart k L H) (hc : Closed.union (fun i => (C i).U) = D.U)

/-- Separation restricts the same operations and labels at the larger scope. -/
theorem separate_natural (h : S ⊆ T) :
    separate C outside D hc S ⋙ Unify.widen C h =
      D.widen h ⋙ separate C outside D hc T := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Conversely, the assembled kernel vector and every comparison are
unchanged if more candidates are subsequently permitted. -/
theorem assemble_natural (h : S ⊆ T) :
    Unify.widen C h ⋙ assemble C outside D hc T =
      assemble C outside D hc S ⋙ D.widen h :=
  Unify.through_inverse (separate_natural C outside D hc h)
    (assemble_separate C outside D hc S) (separate_assemble C outside D hc T)

end SHIGURE.Ariadne.Reassemble
