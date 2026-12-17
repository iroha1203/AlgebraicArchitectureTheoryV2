import Formal.SHIGURE.Part4.Ariadne.TowerRepairRead
import Formal.SHIGURE.Part4.Ariadne.RelabelInverse

/-! # Comparison after identifying the typed names in Construction 11.20 -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n' u' v' r' s'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}
  {W : Type u'} [Quiver.{v'} W] {J : Cells.{u',v',s',r'} W}
  {Z : W → E} {Q : Selection p q Z} {G : Frame J Q}
  {C : Rename.Comparison G H} {M : Layout J} {L : Layout K}
  {T : Triple p q p' q' X Y}
variable (D₀ : Relabel.Marking C M L) (S : Set M.Candidate) (h : Preserves T H H')

/-- First use the typed bijections of Theorem 11.9, then compare on
the common presentation. -/
def Preserves.renamed : Repair G M S ⥤ Repair H' L (Relabel.scope D₀ S) :=
  Relabel.forward D₀ S ⋙ h.repairs L (Relabel.scope D₀ S)

/-- The action on an identified operation is exactly the upper functor. -/
theorem Preserves.renamed_op (a : Repair G M S) (e : Edge W) :
    send T (x := C.names.vertex e.1) (y := C.names.vertex e.2.1)
      ((C.j e.1).inv ≫ a.op e ≫ (C.j e.2.1).hom) =
        ((h.renamed D₀ S).obj a).op (C.names.edges e) := by
  rw [Relabel.op D₀ S a e, Iso.inv_hom_id_assoc]
  exact h.op _ _ _ _

/-- Transport the same actual vertical automorphism through both steps. -/
theorem Preserves.renamed_app {a b : Repair G M S} (f : a ⟶ b) (x : W) :
    ((h.renamed D₀ S).map f).app (C.names.vertex x) =
      vertical T _ (Conjugate.vertical p (C.j x) (f.app x)) :=
  congrArg (vertical T _) (Relabel.app D₀ S f x)

/-- The old candidate correction is conjugated and then mapped by the
homomorphism induced by the upper functor. -/
theorem Preserves.renamed_candidate (a : Repair G M S) (e : M.Candidate) :
    ((h.renamed D₀ S).obj a).coord (Relabel.names D₀ e).val =
      phi T R R' _ (Conjugate.kernel Q R (C.j e.val.2.1) (a.coord e.val)) := by
  have h₁ := h.solve_edge L (Relabel.scope D₀ S) ((Relabel.forward D₀ S).obj a)
  exact (congrArg (fun b => b.val (Relabel.names D₀ e).val) h₁).trans
    (congrArg (phi T R R' _) (Relabel.candidate D₀ S a e))

end SHIGURE.Ariadne.TowerMap
