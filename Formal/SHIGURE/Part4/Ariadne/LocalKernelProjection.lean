import Formal.SHIGURE.Part4.Ariadne.LocalKernelComplex

/-! # Restriction from the ambient relative complex in (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.LocalKernel
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} (P U : Closed K) (R : Selection p q X)

/-- Terms of the relative complex of the ambient pair. -/
abbrev ambient := Four.obj (P.rel0 R) (P.rel1 R) (P.rel2 R) (P.rel3 R)

/-- The ambient differentials in the same universe. -/
abbrev ambientMaps := Four.diff (P.rd0 R) (P.rd1 R) (P.rd2 R)

/-- Project all terms to the closed piece. -/
def projection : ∀ n : ℕ, ambient P R n ⟶ terms P U R n
  | 0 => AddCommGrpCat.ofHom (Four.raised.{max u v s r t} (cut0 P U R))
  | 1 => AddCommGrpCat.ofHom (Four.raised.{max u v s r t} (cut1 P U R))
  | 2 => AddCommGrpCat.ofHom (Four.raised.{max u v s r t} (cut2 P U R))
  | 3 => AddCommGrpCat.ofHom (Four.raised.{max u v s r t} (cut3 P U R))
  | _ + 4 => 𝟙 _

/-- The lifted squares are precisely the three restriction identities. -/
theorem projection_comm (n : ℕ) :
    projection P U R n ≫ maps P U R n = ambientMaps P R n ≫ projection P U R (n + 1) := by
  match n with
  | 0 => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      congrArg ULift.up (d0_cut P U R x.down))
  | 1 => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      congrArg ULift.up (d1_cut P U R x.down))
  | 2 => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      congrArg ULift.up (d2_cut P U R x.down))
  | 3 | _ + 4 => rfl

variable {R} (H : Frame K R)

/-- The cochain map restricting global relative cochains to a closed piece. -/
def toPiece : P.relative H ⟶ complex P U H :=
  CochainComplex.ofHom _ _ (Four.sq _ _ _ (P.rd1_rd0 H) (P.rd2_rd1 H))
    _ _ (Four.sq _ _ _ (d1_d0 P U H) (d2_d1 P U H))
    (projection P U R) (projection_comm P U R)

/-- Projection computes each component of the native cochain map. -/
theorem toPiece_f (n : ℕ) : (toPiece P U H).f n = projection P U R n := rfl

end SHIGURE.Ariadne.LocalKernel
