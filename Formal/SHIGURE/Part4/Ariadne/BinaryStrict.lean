import Formal.SHIGURE.Part4.Ariadne.BinaryMove

/-! # Strict agreement by moving the first repair in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Binary
open CategoryTheory Quiver Limits
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

variable (T : Overlap H P U W)

/-- Extend the actual comparison on the intersection by zero to the first piece. -/
def shift : LocalKernel.C0 P U R :=
  Piece.prolong R.A P.vertices (U.inter_left W).1 T.iso.hom.vertex

/-- The chosen comparison on the first piece keeps all its overlap components. -/
theorem shift_spec :
    (Patch.restrictHom (U.inter_left W) (moveHom T.fst (shift T))).vertex =
      T.iso.hom.vertex := by
  rw [Patch.vertex_restrict, move_vertex]
  exact Piece.restrict_prolong R.A P.vertices (U.inter_left W).1 T.iso.hom.vertex

/-- The actual vertical isomorphism at each shared vertex is the prescribed one. -/
theorem shift_app (x : (U.inter W).vertices) :
    (moveHom T.fst (shift T)).app ⟨x.val, x.property.1⟩ = T.iso.hom.app x :=
  app_of_vertex _ _ (shift_spec T) x

/-- After moving the first repair the restrictions agree exactly. -/
theorem strict :
    (moved T.fst (shift T)).restrict (U.inter_left W) =
      T.snd.restrict (U.inter_right W) :=
  same_target _ _ (shift_spec T)

end SHIGURE.Ariadne.Binary
